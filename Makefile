# make            the six builds: build/lean_launch_{amm,cpmm,damm}.so (mainnet) and *_devnet.so (Lean 4.36,
#                 lean-toolchain; lean-solana-kit v0.2.0)
# make test       run them in LiteSVM (tests/, Rust) with the real SPL Token, Token-2022, the Lean AMM build and
#                 the Raydium CPMM and Meteora DAMM v2 programs dumped from mainnet (make venues): every
#                 instruction, every refusal, and a long random run (STEPS=, SEED=)
# make proofs     check the standard (standard/FairPresale) and the program's theorems (LeanLaunch/Proofs), and
#                 print what each rests on
# make web-test   web/launch.js against the LiteSVM fixtures (web/test/fixtures.json; make web-fixtures rewrites them)
# make check-built  the .so files are build/SHA256SUMS, rebuilt from the proven source byte for byte, and the ones
#                 the last make test ran (build/test.log)
# make venues     dump the two venue programs from mainnet over public RPC into tests/fixtures/ (not committed)
#
# The box is shared with a live validator: every Lean build runs through scripts/run.sh (nice, 4 threads, a hard
# memory cap).
LAKE ?= lake
RUN ?= scripts/run.sh
SOLANA ?= $(HOME)/.local/share/solana/install/releases/4.3.0/solana-release/bin/solana
RPC ?= https://solana-rpc.publicnode.com
VENUES = amm cpmm damm
BUILDS = $(addprefix build/lean_launch_,$(addsuffix .so,$(VENUES) $(addsuffix _devnet,$(VENUES))))
# the test builds (LiteSVM only, never deployed): the mainnet builds with USDC launches on
TESTS = $(addprefix build/lean_launch_,$(addsuffix _test.so,$(VENUES)))

all: $(BUILDS) $(TESTS)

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

venues: tests/fixtures/raydium_cpmm.so tests/fixtures/damm_v2.so
tests/fixtures/raydium_cpmm.so:
	$(SOLANA) program dump -u $(RPC) CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C $@
tests/fixtures/damm_v2.so:
	$(SOLANA) program dump -u $(RPC) cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG $@

test: all venues
	nice cargo run --release --manifest-path tests/Cargo.toml | tee build/test.log | tail -1

# the six .so are the ones recorded (build/SHA256SUMS), a build of the source the proofs check gives the same bytes,
# and the last `make test` (build/test.log) ran those bytes and passed
check-built: all
	sha256sum -c build/SHA256SUMS
	rm -rf build/tmp && mkdir -p build/tmp
	$(foreach v,$(VENUES) $(addsuffix _devnet,$(VENUES)),$(RUN) $(LAKE) exe lean-svm build LeanLaunch.Program LeanLaunch.$(entry_$(v)) -o build/tmp/lean_launch_$(v).so > /dev/null && cmp build/tmp/lean_launch_$(v).so build/lean_launch_$(v).so &&) true
	while read h f; do grep -q "$$f sha256 $$h" build/test.log || { echo "$$f: not the build the tests ran"; exit 1; }; done < build/SHA256SUMS
	grep -q " 0 failed" build/test.log
	@echo "check-built: the builds are the source's, recorded, and tested"

sums: all
	sha256sum $(BUILDS) > build/SHA256SUMS

# the kernel-evaluated witnesses alone (each needs most of the memory cap), then the rest
proofs:
	$(RUN) $(LAKE) build FairPresale LeanLaunch.Proofs.Slots
	$(RUN) $(LAKE) build LeanLaunch.Proofs.Witness
	$(RUN) $(LAKE) build LeanLaunch.Proofs.WitnessFin
	$(RUN) $(LAKE) build LeanLaunch
	$(RUN) $(LAKE) env lean scripts/Axioms.lean

web-fixtures: all venues
	STEPS=300 FIXTURES=$(CURDIR)/web/test/fixtures.json nice cargo run --release --manifest-path tests/Cargo.toml > /dev/null || true

web-test:
	node web/test/launch.mjs

.PHONY: all test proofs venues web-fixtures web-test check-built sums
