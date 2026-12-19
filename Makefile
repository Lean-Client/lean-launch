# make            the devnet builds build/lean_launch_{amm,cpmm,damm}_devnet.so and the LiteSVM-only ones (Lean 4.36,
#                 lean-toolchain; lean-solana-kit v0.2.0)
# make mainnet    the mainnet builds build/lean_launch_{amm,cpmm,damm}.so: refused while the owner's two fee
#                 addresses are placeholders (scripts/keys.mjs)
# make test       run them in LiteSVM (tests/, Rust) with the real SPL Token, Token-2022, the Lean AMM build and
#                 the Raydium CPMM and Meteora DAMM v2 programs dumped from mainnet (make venues): every
#                 instruction, every refusal, and a long random run (STEPS=, SEED=)
# make proofs     check the standard (standard/FairPresale) and the program's theorems (LeanLaunch/Proofs), and
#                 print what each rests on
# make web-test   web/launch.js against the LiteSVM fixtures (web/test/fixtures.json; make web-fixtures rewrites them)
# make check-built  the .so files are build/SHA256SUMS, rebuilt from the proven source byte for byte, and the ones
#                 the last make test ran (build/test.log)
# make venues     dump the venue programs (and Raydium's locking program, Metaplex) from mainnet (RPC: $HELIUS_RPC_URL) into tests/fixtures/ (not committed)
# make features   tests/features.txt: the runtime features active on both devnet and mainnet, which LiteSVM runs with
#                 (RPC: $HELIUS_DEVNET_RPC_URL, $HELIUS_RPC_URL)
#
# The box is shared with a live validator: every Lean build runs through scripts/run.sh (nice, 4 threads, a hard
# memory cap).
LAKE ?= lake
RUN ?= scripts/run.sh
SOLANA ?= $(HOME)/.local/share/solana/install/releases/4.3.0/solana-release/bin/solana
# the RPC for `make venues`: our Helius endpoint, from the environment (never written down here)
RPC ?= $(HELIUS_RPC_URL)
VENUES = amm cpmm damm
MAINNET = $(addprefix build/lean_launch_,$(addsuffix .so,$(VENUES)))
DEVNET = $(addprefix build/lean_launch_,$(addsuffix _devnet.so,$(VENUES)))
# LiteSVM only, never deployed: the mainnet code as it is (*_main_test.so, whatever the fee addresses) and with USDC
# launches on (*_test.so)
TESTS = $(addprefix build/lean_launch_,$(addsuffix _test.so,$(VENUES)) $(addsuffix _main_test.so,$(VENUES)))
# the builds recorded in build/SHA256SUMS: the mainnet ones once they can be made
BUILDS = $(DEVNET) $(if $(shell grep -l PLACEHOLDER LeanLaunch/Keys.lean),,$(MAINNET))

all: $(DEVNET) $(TESTS)
mainnet: $(MAINNET)

$(MAINNET): | mainnet-keys
mainnet-keys:
	@! grep -q PLACEHOLDER LeanLaunch/Keys.lean || { echo "the mainnet fee addresses are placeholders: set them in scripts/keys.mjs, run node scripts/keys.mjs"; exit 1; }

build/lean_launch_%.so: LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain
	$(RUN) $(LAKE) build LeanLaunch.Program
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Program LeanLaunch.$(entry_$*) -o $@ > /dev/null
	sha256sum $@

entry_amm = entrypointAmm
entry_cpmm = entrypointCpmm
entry_damm = entrypointDamm
entry_amm_devnet = entrypointAmmDevnet
entry_cpmm_devnet = entrypointCpmmDevnet
entry_damm_devnet = entrypointDammDevnet
entry_amm_test = entrypointAmmTest
entry_cpmm_test = entrypointCpmmTest
entry_damm_test = entrypointDammTest
entry_amm_main_test = entrypointAmm
entry_cpmm_main_test = entrypointCpmm
entry_damm_main_test = entrypointDamm

venues: tests/fixtures/raydium_cpmm.so tests/fixtures/damm_v2.so tests/fixtures/raydium_lock.so tests/fixtures/mpl_metadata.so
tests/fixtures/raydium_lock.so:
	@test -n "$(RPC)" || { echo "set HELIUS_RPC_URL (or RPC)"; exit 1; }
	$(SOLANA) program dump -u $(RPC) LockrWmn6K5twhz3y9w1dQERbmgSaRkfnTeTKbpofwE $@
tests/fixtures/mpl_metadata.so:
	@test -n "$(RPC)" || { echo "set HELIUS_RPC_URL (or RPC)"; exit 1; }
	$(SOLANA) program dump -u $(RPC) metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s $@
tests/fixtures/raydium_cpmm.so:
	@test -n "$(RPC)" || { echo "set HELIUS_RPC_URL (or RPC)"; exit 1; }
	$(SOLANA) program dump -u $(RPC) CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C $@
tests/fixtures/damm_v2.so:
	@test -n "$(RPC)" || { echo "set HELIUS_RPC_URL (or RPC)"; exit 1; }
	$(SOLANA) program dump -u $(RPC) cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG $@

features:
	@test -n "$(RPC)" -a -n "$(HELIUS_DEVNET_RPC_URL)" || { echo "set HELIUS_RPC_URL and HELIUS_DEVNET_RPC_URL"; exit 1; }
	@$(SOLANA) feature status -u "$(HELIUS_DEVNET_RPC_URL)" --display-all --output json > build/features-devnet.json
	@$(SOLANA) feature status -u "$(RPC)" --display-all --output json > build/features-mainnet.json
	node scripts/features.mjs build/features-devnet.json build/features-mainnet.json > tests/features.txt

test: all $(BUILDS) venues
	nice cargo run --release --manifest-path tests/Cargo.toml | tee build/test.log | tail -1

# the recorded .so (build/SHA256SUMS) are the ones a build of the source the proofs check gives, byte for byte, and
# the last `make test` (build/test.log) ran those bytes and passed
check-built: $(BUILDS)
	sha256sum -c build/SHA256SUMS
	# A source archive can have equal timestamps, so no .so recipe prepared the module.
	$(RUN) $(LAKE) build LeanLaunch.Program
	rm -rf build/tmp && mkdir -p build/tmp
	while read h f; do v=$${f#build/lean_launch_}; v=$${v%.so}; e=$$(make -s print-entry V=$$v); \
	  $(RUN) $(LAKE) exe lean-svm build LeanLaunch.Program LeanLaunch.$$e -o build/tmp/$$v.so > /dev/null && cmp build/tmp/$$v.so $$f || exit 1; done < build/SHA256SUMS
	while read h f; do grep -q "$$f sha256 $$h" build/test.log || { echo "$$f: not the build the tests ran"; exit 1; }; done < build/SHA256SUMS
	grep -q " 0 failed" build/test.log
	@echo "check-built: the builds are the source's, recorded, and tested"

sums: $(BUILDS)
	sha256sum $(BUILDS) > build/SHA256SUMS

print-entry:
	@echo $(entry_$(V))

# the kernel-evaluated witness alone, then the rest
proofs:
	$(RUN) $(LAKE) build FairPresale LeanLaunch.Proofs.Slots
	$(RUN) $(LAKE) build LeanLaunch.Proofs.Witness
	$(RUN) $(LAKE) build LeanLaunch
	$(RUN) $(LAKE) env lean scripts/Axioms.lean

web-fixtures: all venues
	STEPS=300 FIXTURES=$(CURDIR)/web/test/fixtures.json nice cargo run --release --manifest-path tests/Cargo.toml > /dev/null || true

web-test:
	node web/test/launch.mjs

.PHONY: all mainnet mainnet-keys features test proofs venues web-fixtures web-test check-built sums print-entry

# Capped sales use separate programs. No v5 binary or pinned hash changes.
CAPPED_MAIN = $(addprefix build/lean_launch_,$(addsuffix _capped.so,$(VENUES)))
CAPPED_DEV = $(addprefix build/lean_launch_,$(addsuffix _capped_devnet.so,$(VENUES)))
CAPPED_TEST = $(addprefix build/lean_launch_,$(addsuffix _capped_test.so,$(VENUES)))
CAPPED = $(CAPPED_MAIN) $(CAPPED_DEV) $(CAPPED_TEST)

capped: $(CAPPED)
capped-mainnet: $(CAPPED_MAIN)
capped-devnet: $(CAPPED_DEV)
$(CAPPED_MAIN): | mainnet-keys

$(CAPPED): build/lean_launch_%.so: LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain
	$(RUN) $(LAKE) build LeanLaunch.Capped
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Capped LeanLaunch.Capped.$(entry_$(subst _capped,,$*)) -o $@ > /dev/null
	sha256sum $@

capped-test: capped venues
	$(RUN) env CARGO_BUILD_JOBS=2 cargo test --release --offline --locked --manifest-path tests/Cargo.toml wallet_cap:: -- --ignored --test-threads=1

capped-proofs:
	scripts/check-capped-proofs.sh

# Recompile each entrypoint independently, including when the working binaries exist.
# Use the full expected list, so a partial or stale checksums file cannot pass.
check-capped-built: $(CAPPED_MAIN) $(CAPPED_DEV)
	sha256sum $(CAPPED_MAIN) $(CAPPED_DEV) | cmp - build/CAPPED-SHA256SUMS
	$(RUN) $(LAKE) build LeanLaunch.Capped
	@set -eu; tmp=$$(mktemp -d build/replay.XXXXXXXX); trap 'rm -rf -- "$$tmp"' EXIT; \
	for f in $(CAPPED_MAIN) $(CAPPED_DEV); do \
	  v=$${f#build/lean_launch_}; v=$${v%.so}; base=$$(printf '%s' "$$v" | sed 's/_capped//'); \
	  e=$$($(MAKE) --no-print-directory -s print-entry V="$$base"); test -n "$$e"; \
	  $(RUN) $(LAKE) exe lean-svm build LeanLaunch.Capped LeanLaunch.Capped.$$e -o "$$tmp/$$v.so" > /dev/null; \
	  cmp "$$tmp/$$v.so" "$$f"; echo "$$f matches"; \
	done

.PHONY: capped capped-mainnet capped-devnet capped-test capped-proofs check-capped-built

# Scheduled sale variants. The two original release manifests remain unchanged.
SCHEDULED = $(foreach v,amm cpmm damm,build/lean_launch_$(v)_scheduled.so build/lean_launch_$(v)_scheduled_capped.so)
.PHONY: scheduled check-scheduled scheduled-test scheduled-proofs
scheduled: $(SCHEDULED)
entry_amm_scheduled = entrypointAmm
entry_cpmm_scheduled = entrypointCpmm
entry_damm_scheduled = entrypointDamm
entry_amm_scheduled_capped = entrypointAmmCapped
entry_cpmm_scheduled_capped = entrypointCpmmCapped
entry_damm_scheduled_capped = entrypointDammCapped
$(SCHEDULED): build/lean_launch_%.so: LeanLaunch/Scheduled.lean LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean
	$(RUN) $(LAKE) --no-cache build +LeanLaunch.Scheduled:olean
	@mkdir -p build
	$(RUN) $(LAKE) --no-cache exe lean-svm build LeanLaunch.Scheduled LeanLaunch.Scheduled.$(entry_$*) -o $@ > /dev/null
check-scheduled:
	$(MAKE) -B -j1 scheduled
	sha256sum -c build/SCHEDULED-SHA256SUMS
	node scripts/check-scheduled-fees.mjs
scheduled-test: scheduled
	$(RUN) cargo test --offline --locked --release --manifest-path tests/Cargo.toml --features scheduled -j1 wallet_cap::scheduled:: -- --test-threads=1
scheduled-proofs:
	sh scripts/check-scheduled-proofs.sh

# Scheduled SOL and USDC launches for Lean AMM v2. No implicit builds or deploys.
AMM_V2 = $(addprefix build/lean_launch_,$(addsuffix .so,amm_v2 amm_v2_capped amm_v2_capped_devnet amm_v2_devnet))
entry_amm_v2 = entrypoint
entry_amm_v2_capped = entrypointCapped
entry_amm_v2_devnet = entrypointDevnet
entry_amm_v2_capped_devnet = entrypointCappedDevnet

amm-v2: $(AMM_V2)
$(AMM_V2): build/lean_launch_%.so: LeanLaunch/AmmV2.lean LeanLaunch/Scheduled.lean LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain | mainnet-keys
	$(RUN) $(LAKE) build LeanLaunch.AmmV2
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.AmmV2 LeanLaunch.AmmV2.$(entry_$*) -o $@ > /dev/null

check-amm-v2-built: $(AMM_V2)
	sha256sum $(AMM_V2) | cmp - build/AMM-V2-SHA256SUMS
	$(RUN) $(LAKE) build LeanLaunch.AmmV2
	@set -eu; tmp=$$(mktemp -d build/replay.XXXXXXXX); trap 'rm -rf -- "$$tmp"' EXIT; \
	for f in $(AMM_V2); do \
	  v=$${f#build/lean_launch_}; v=$${v%.so}; \
	  e=$$($(MAKE) --no-print-directory -s print-entry V="$$v"); test -n "$$e"; \
	  $(RUN) $(LAKE) exe lean-svm build LeanLaunch.AmmV2 LeanLaunch.AmmV2.$$e -o "$$tmp/$$v.so" > /dev/null; \
	  cmp "$$tmp/$$v.so" "$$f"; echo "$$f matches"; \
	done

# Offline. Prepare the fixtures described in AMM-V2.md first.
amm-v2-test: check-amm-v2-built
	$(RUN) env CARGO_BUILD_JOBS=1 cargo test --features scheduled --release --offline --locked --manifest-path tests/Cargo.toml amm_v2:: -- --ignored --nocapture --test-threads=1
	node --test web/test/ammV2.mjs web/test/venue4Position.mjs

.PHONY: amm-v2 check-amm-v2-built amm-v2-test

.PHONY: amm-v2-proofs
amm-v2-proofs:
	scripts/check-amm-v2-proofs.sh

# Separate candidates, never used to rebuild a frozen release.
CREATOR = $(addprefix build/lean_launch_,$(addsuffix .so,creator creator_capped creator_capped_devnet creator_devnet))
entry_creator = entrypoint
entry_creator_capped = entrypointCapped
entry_creator_devnet = entrypointDevnet
entry_creator_capped_devnet = entrypointCappedDevnet

creator: $(CREATOR)
$(CREATOR): build/lean_launch_%.so: LeanLaunch/Creator.lean LeanLaunch/CreatorCap.lean LeanLaunch/CreatorToken.lean LeanLaunch/CreatorPool.lean LeanLaunch/AmmV2.lean LeanLaunch/Scheduled.lean LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain | mainnet-keys
	$(RUN) $(LAKE) build LeanLaunch.Creator
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Creator LeanLaunch.Creator.$(entry_$*) -o $@ > /dev/null

check-creator-built: $(CREATOR)
	sha256sum $(CREATOR) | cmp - build/CREATOR-SHA256SUMS
	$(RUN) $(LAKE) build LeanLaunch.Creator
	@set -eu; tmp=$$(mktemp -d build/replay.XXXXXXXX); trap 'rm -rf -- "$$tmp"' EXIT; \
	for f in $(CREATOR); do \
	  v=$${f#build/lean_launch_}; v=$${v%.so}; \
	  e=$$($(MAKE) --no-print-directory -s print-entry V="$$v"); test -n "$$e"; \
	  $(RUN) $(LAKE) exe lean-svm build LeanLaunch.Creator LeanLaunch.Creator.$$e -o "$$tmp/$$v.so" > /dev/null; \
	  cmp "$$tmp/$$v.so" "$$f"; echo "$$f matches"; \
	done

# Offline. Prepare the fixtures described in CREATOR.md first.
.PHONY: creator check-creator-built creator-test
creator-test: check-creator-built creator-proofs tests/fixtures/test_hook.so
	$(RUN) env CARGO_BUILD_JOBS=1 cargo test --features scheduled --release --offline --locked --manifest-path tests/Cargo.toml creator_ -- --ignored --test-threads=1
	node --test web/test/ammV2.mjs web/test/ammV2Fees.mjs web/test/venue4Position.mjs web/test/creatorHook.mjs
	node scripts/check-creator-announce.mjs --offline

.PHONY: creator-proofs
creator-proofs:
	sh scripts/check-creator-proofs.sh

tests/fixtures/test_hook.so: LeanLaunch/TestHook.lean lakefile.toml lean-toolchain
	mkdir -p tests/fixtures
	$(RUN) $(LAKE) build LeanLaunch.TestHook
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.TestHook LeanLaunch.TestHook.entrypoint -o $@ > /dev/null

# Isolated Fair Launch DLMM build. DLMM_ELF is the independently obtained
# mainnet ProgramData payload, excluding the 45-byte loader header.
.PHONY: dlmm check-dlmm-built dlmm-proofs dlmm-test
dlmm: build/lean_launch_dlmm.so
build/lean_launch_dlmm.so: LeanLaunch/Dlmm.lean LeanLaunch/CreatorCap.lean LeanLaunch/Scheduled.lean LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain | mainnet-keys
	$(RUN) $(LAKE) build LeanLaunch.Dlmm
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Dlmm LeanLaunch.Dlmm.entrypoint -o $@ > /dev/null

check-dlmm-built: dlmm
	sha256sum -c build/DLMM-SHA256SUMS
	$(RUN) $(LAKE) build LeanLaunch.Dlmm
	@set -eu; tmp=$$(mktemp -d build/replay.XXXXXXXX); trap 'rm -rf -- "$$tmp"' EXIT; \
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Dlmm LeanLaunch.Dlmm.entrypoint -o "$$tmp/dlmm.so" >/dev/null; \
	cmp build/lean_launch_dlmm.so "$$tmp/dlmm.so"

dlmm-proofs:
	sh scripts/check-dlmm-proofs.sh

dlmm-test: check-dlmm-built dlmm-proofs
	node --test web/test/dlmm.mjs
	$(RUN) env CARGO_BUILD_JOBS=1 cargo test --features scheduled --release --offline --locked --manifest-path tests/Cargo.toml dlmm_ -- --ignored --test-threads=1

# Separate programs for independent pool and contributor token allocations.
SPLIT = $(addprefix build/lean_launch_split_,$(addsuffix .so,creator cpmm damm dlmm))
entry_split_creator = entrypointCreator
entry_split_cpmm = entrypointCpmm
entry_split_damm = entrypointDamm
entry_split_dlmm = entrypointDlmm

.PHONY: split check-split-built split-test
split: $(SPLIT)
$(SPLIT): build/lean_launch_%.so: LeanLaunch/Split.lean LeanLaunch/Dlmm.lean LeanLaunch/Creator.lean LeanLaunch/CreatorCap.lean LeanLaunch/CreatorToken.lean LeanLaunch/CreatorPool.lean LeanLaunch/AmmV2.lean LeanLaunch/Scheduled.lean LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain | mainnet-keys
	$(RUN) $(LAKE) build LeanLaunch.Split
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Split LeanLaunch.Split.$(entry_$*) -o $@ > /dev/null

check-split-built: $(SPLIT)
	sha256sum $(SPLIT) | cmp - build/SPLIT-SHA256SUMS
	$(RUN) $(LAKE) build LeanLaunch.Split
	@set -eu; tmp=$$(mktemp -d build/replay.XXXXXXXX); trap 'rm -rf -- "$$tmp"' EXIT; \
	for f in $(SPLIT); do \
	  v=$${f#build/lean_launch_}; v=$${v%.so}; \
	  e=$$($(MAKE) --no-print-directory -s print-entry V="$$v"); test -n "$$e"; \
	  $(RUN) $(LAKE) exe lean-svm build LeanLaunch.Split LeanLaunch.Split.$$e -o "$$tmp/$$v.so" > /dev/null; \
	  cmp "$$tmp/$$v.so" "$$f"; echo "$$f matches"; \
	done

# Offline, with the venue fixtures and DLMM_ELF available.
split-test: check-split-built split-proofs tests/fixtures/test_hook.so
	$(RUN) env CARGO_BUILD_JOBS=1 cargo test --features scheduled --release --offline --locked --manifest-path tests/Cargo.toml split_ -- --ignored --test-threads=1

.PHONY: split-proofs
split-proofs:
	sh scripts/check-split-proofs.sh

# Immediate or scheduled opening with at least one complete day of funding.
INSTANT = $(addprefix build/lean_launch_instant_,$(addsuffix .so,creator cpmm damm dlmm))
entry_instant_creator = entrypointCreator
entry_instant_cpmm = entrypointCpmm
entry_instant_damm = entrypointDamm
entry_instant_dlmm = entrypointDlmm

.PHONY: instant check-instant-built instant-test
instant: $(INSTANT)
$(INSTANT): build/lean_launch_%.so: LeanLaunch/Instant.lean LeanLaunch/Split.lean LeanLaunch/Dlmm.lean LeanLaunch/Creator.lean LeanLaunch/CreatorCap.lean LeanLaunch/CreatorToken.lean LeanLaunch/CreatorPool.lean LeanLaunch/AmmV2.lean LeanLaunch/Scheduled.lean LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain | mainnet-keys
	$(RUN) $(LAKE) build LeanLaunch.Instant
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Instant LeanLaunch.Instant.$(entry_$*) -o $@ > /dev/null

check-instant-built: $(INSTANT)
	sha256sum $(INSTANT) | cmp - build/INSTANT-SHA256SUMS
	$(RUN) $(LAKE) build LeanLaunch.Instant
	@set -eu; tmp=$$(mktemp -d build/replay.XXXXXXXX); trap 'rm -rf -- "$$tmp"' EXIT; \
	for f in $(INSTANT); do \
	  v=$${f#build/lean_launch_}; v=$${v%.so}; \
	  e=$$($(MAKE) --no-print-directory -s print-entry V="$$v"); test -n "$$e"; \
	  $(RUN) $(LAKE) exe lean-svm build LeanLaunch.Instant LeanLaunch.Instant.$$e -o "$$tmp/$$v.so" > /dev/null; \
	  cmp "$$tmp/$$v.so" "$$f"; echo "$$f matches"; \
	done

# Offline, with the venue fixtures and DLMM_ELF available.
instant-test: check-instant-built instant-proofs tests/fixtures/test_hook.so
	$(RUN) env CARGO_BUILD_JOBS=1 cargo test -j1 --features scheduled --release --offline --locked --manifest-path tests/Cargo.toml instant_ -- --ignored --test-threads=1

.PHONY: instant-proofs
instant-proofs:
	sh scripts/check-instant-proofs.sh

# Legacy SPL raise mints, with the instant terms and the same four venues.
QUOTE = $(addprefix build/lean_launch_quote_,$(addsuffix .so,creator cpmm damm dlmm))
entry_quote_creator = entrypointCreator
entry_quote_cpmm = entrypointCpmm
entry_quote_damm = entrypointDamm
entry_quote_dlmm = entrypointDlmm

.PHONY: quote check-quote-built quote-test
quote: $(QUOTE)
$(QUOTE): build/lean_launch_%.so: LeanLaunch/Quote.lean LeanLaunch/Quote2022.lean LeanLaunch/Instant.lean LeanLaunch/Split.lean LeanLaunch/Dlmm.lean LeanLaunch/Creator.lean LeanLaunch/CreatorCap.lean LeanLaunch/CreatorToken.lean LeanLaunch/CreatorPool.lean LeanLaunch/AmmV2.lean LeanLaunch/Scheduled.lean LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain | mainnet-keys
	$(RUN) $(LAKE) build LeanLaunch.Quote
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Quote LeanLaunch.Quote.$(entry_$*) -o $@ > /dev/null

check-quote-built: $(QUOTE)
	sha256sum $(QUOTE) | cmp - build/QUOTE-SHA256SUMS
	$(RUN) $(LAKE) build LeanLaunch.Quote
	@set -eu; tmp=$$(mktemp -d build/replay.XXXXXXXX); trap 'rm -rf -- "$$tmp"' EXIT; \
	for f in $(QUOTE); do \
	  v=$${f#build/lean_launch_}; v=$${v%.so}; \
	  e=$$($(MAKE) --no-print-directory -s print-entry V="$$v"); test -n "$$e"; \
	  $(RUN) $(LAKE) exe lean-svm build LeanLaunch.Quote LeanLaunch.Quote.$$e -o "$$tmp/$$v.so" > /dev/null; \
	  cmp "$$tmp/$$v.so" "$$f"; echo "$$f matches"; \
	done

# Offline, with the venue fixtures and DLMM_ELF available.
quote-test: check-quote-built quote-proofs tests/fixtures/test_hook.so
	$(RUN) env CARGO_BUILD_JOBS=1 cargo test -j1 --features scheduled --release --offline --locked --manifest-path tests/Cargo.toml quote_mint_ -- --ignored --test-threads=1

.PHONY: quote-proofs
quote-proofs:
	sh scripts/check-quote-proofs.sh

# Lean AMM v2 only. A separate Token-2022 quote adapter for hooks and fees.
EXTENDED_QUOTE = build/lean_launch_extended_quote_creator.so
entry_extended_quote_creator = entrypointCreator

.PHONY: extended-quote check-extended-quote-built extended-quote-test
extended-quote: $(EXTENDED_QUOTE)
$(EXTENDED_QUOTE): build/lean_launch_%.so: LeanLaunch/ExtendedQuote.lean LeanLaunch/Quote.lean LeanLaunch/Quote2022.lean LeanLaunch/Instant.lean LeanLaunch/Split.lean LeanLaunch/Dlmm.lean LeanLaunch/Creator.lean LeanLaunch/CreatorCap.lean LeanLaunch/CreatorToken.lean LeanLaunch/CreatorPool.lean LeanLaunch/AmmV2.lean LeanLaunch/Scheduled.lean LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain | mainnet-keys
	$(RUN) $(LAKE) build LeanLaunch.ExtendedQuote
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.ExtendedQuote LeanLaunch.ExtendedQuote.$(entry_$*) -o $@ > /dev/null

check-extended-quote-built: $(EXTENDED_QUOTE)
	sha256sum $(EXTENDED_QUOTE) | cmp - build/EXTENDED-QUOTE-SHA256SUMS
	$(RUN) $(LAKE) build LeanLaunch.ExtendedQuote
	@set -eu; tmp=$$(mktemp -d build/replay.XXXXXXXX); trap 'rm -rf -- "$$tmp"' EXIT; \
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.ExtendedQuote LeanLaunch.ExtendedQuote.entrypointCreator -o "$$tmp/creator.so" > /dev/null; \
	cmp "$$tmp/creator.so" "$<"; echo "$< matches"

.PHONY: extended-quote-proofs
extended-quote-proofs:
	sh scripts/check-extended-quote-proofs.sh

extended-quote-test: check-extended-quote-built extended-quote-proofs tests/fixtures/test_hook.so
	$(RUN) env CARGO_BUILD_JOBS=1 cargo test -j1 --features scheduled --release --offline --locked --manifest-path tests/Cargo.toml extended_quote_ -- --ignored --test-threads=1

# Pump.fun SOL launches. Offline replay after preparing PUMP_FIXTURES.
PUMP = build/lean_launch_pump.so
.PHONY: pump check-pump-built pump-proofs pump-test
pump: $(PUMP)
$(PUMP): LeanLaunch/Pump.lean LeanLaunch/PumpMath.lean LeanLaunch/PumpCpi.lean LeanLaunch/CreatorCap.lean LeanLaunch/Capped.lean LeanLaunch/Program.lean LeanLaunch/Calls.lean LeanLaunch/Keys.lean lakefile.toml lean-toolchain | mainnet-keys
	$(RUN) $(LAKE) build LeanLaunch.Pump
	mkdir -p build
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Pump LeanLaunch.Pump.entrypoint -o $@ > /dev/null

check-pump-built: $(PUMP)
	sha256sum $(PUMP) | cmp - build/PUMP-SHA256SUMS
	$(RUN) $(LAKE) build LeanLaunch.Pump
	@set -eu; tmp=$$(mktemp -d build/replay.XXXXXXXX); trap 'rm -rf -- "$$tmp"' EXIT; \
	$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Pump LeanLaunch.Pump.entrypoint -o "$$tmp/pump.so" > /dev/null; \
	cmp "$$tmp/pump.so" "$<"; echo "$< matches"

pump-proofs:
	sh scripts/check-pump-proofs.sh

pump-test: check-pump-built pump-proofs
	$(RUN) env CARGO_BUILD_JOBS=1 PUMP_WEB=1 cargo test -j1 --release --locked --offline --manifest-path tests/Cargo.toml --features scheduled pump:: -- --include-ignored --test-threads=1
