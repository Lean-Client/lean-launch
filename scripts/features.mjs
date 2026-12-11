// The features active on both devnet and mainnet (`solana feature status --display-all --output json` of each, the
// file paths as arguments), one id per line: tests/features.txt, the feature set the LiteSVM chain runs with.
import { readFileSync } from 'fs'
const on = f => new Set(JSON.parse(readFileSync(f)).features.filter(x => x.status === 'active').map(x => x.id))
const [dev, main] = process.argv.slice(2).map(on)
console.log([...dev].filter(id => main.has(id)).sort().join('\n'))
