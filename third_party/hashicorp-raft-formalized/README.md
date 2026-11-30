# hashicorp-raft-formalized, vendored (TLA+ only)

From [antithesishq/hashicorp-raft-formalized](https://github.com/antithesishq/hashicorp-raft-formalized),
commit `abcc6e40ec7a082a480be956981f345aa989664c` (2026-11-20), directory `antithesis-fm/`, unmodified,
under the Mozilla Public License 2.0 (`LICENSE`, the repository's: `antithesis-fm/` carries no license
of its own). Their README says the directory is "almost entirely AI-generated", a research
demonstration, not a maintained work.

| Here | There | Lines | sha256 | What |
|---|---|---|---|---|
| `spec/HashicorpRaft.tla` | `antithesis-fm/spec/HashicorpRaft.tla` | 587 | `d41436646fea8a59b1cd394e882a99339b52769379eb421819e6055039c623a7` | the model; the file their TLAPS proofs are about (`spec/proof/spec.sha256` pins this hash) |
| `spec/RaftBinding.tla` | `antithesis-fm/spec/RaftBinding.tla` | 808 | `64aea05e10108c817e1b1f0aee817b94b81ed9f0d2653f77a02ce227de6571bf` | the trace binding: report → model actions |
| `spec/RaftBinding.cfg` | same | 13 | `d728264fa2e136647aa21775f1080ce7b1c9a5354d1d13414023af938c0b9eb9` | 3 servers `raft1..raft3`, pre-vote on, snapshots on (the default) |
| `spec/RaftBindingNoPV.cfg` | same | 13 | `914fdb7814573e0e18d370e01b79c19b7959d170f60bf22b3274375f5c9d50db` | 3 servers, pre-vote off |
| `spec/RaftBinding5.cfg` | same | 13 | `adca060585fa1bc009369decf1ffb79998cf8f195c38cf961d03cf9404d5ba69` | 5 servers `raft1..raft5`, pre-vote on |
| `spec/RaftBindingNoPV5.cfg` | same | 13 | `29ada5f86e5eac999e83deb73a365db13a875dffce512b8ba2b7c706e6ec90fb` | 5 servers, pre-vote off |
| `spec/manifest.json` | same | 9 | `682fc7861d1e5224316570baae8b43fb161f15c67c045b4856a61e6ddf2e8572` | `streamcheck.py`'s manifest (its tool paths are relative to their checkout) |
| `tracekit/tla/TraceKit.tla` | `antithesis-fm/tracekit/tla/TraceKit.tla` | 55 | `1fc391b6d5d06468dc25fdc917aee6300ab4440176d342ed721dd9c237a4db09` | the stream conventions the binding extends |

`TraceKit.tla` is byte-identical to `third_party/etcd-raft-formalized/tracekit/tla/TraceKit.tla` (same
sha256). It is vendored again here anyway, so that this directory is complete on its own and each
vendored tree is exactly a subtree of its source repository.

Their recorded report streams (`antithesis-fm/traces/<name>/stream.ndjson`, with each directory's
`config`, the configuration it is checked under, `RaftBinding.cfg` if absent) are kept, gzipped, as
fixtures of the differential test (`examples/dsverify/hraft/examples/antithesis/check/testdata/traces/`);
their sha256 before compression:

| Stream | Events | sha256 |
|---|---|---|
| `traces/chaos/stream.ndjson` | 6836 | `396e5bd3e81e01d54a3c1fe3cf5216424110216ce2244b4d6313e8d982a73df6` |
| `traces/cuts/stream.ndjson` | 6732 | `fc359ca1bfb6e51ebaf154c8620c177d3e358478d9ff2350cbd18fedba27d63f` |
| `traces/five/stream.ndjson` | 8892 | `664e0f1d505558e0740783ec35f9b6b966ef129e75e1dc357bb05018fdf53e8e` |
| `traces/happy/stream.ndjson` | 4815 | `5f5107717afeb750e83632e0e676c90091f8cb09118d51f339d757365ce34532` |
| `traces/kills/stream.ndjson` | 8172 | `ba7d31806f2a33183de0a12f902bff4431d8e5cff8aa834ecf49e52ae04b5999` |
| `traces/prevote/stream.ndjson` | 4808 | `8ffe26ae47e8677bbe8d43abe56d8c2cd64a46a01b5cac88253cadc4de4b96d0` |
| `traces/snap/stream.ndjson` | 12511 | `c954df89f104ad0f25898373423c5a59796480d897589edaec9577d624e94bfb` |

Used by `examples/dsverify/hraft/examples/antithesis/check`, a Go transcription of `HashicorpRaft.tla`
and `RaftBinding.tla` whose functions cite these files' line numbers (`notes/hraft-antithesis-plan.md`).
Not vendored: their TLAPS and Veil proofs, the model-checking configurations (`MC*`), their Go server
(`server/`), Rust driver (`driver/`), patches (`patches/`) and checker scripts (`tracekit/check`,
`scripts/`); the differential test's fixture generator (`check/testdata/gen-fixtures.sh`) runs those
from a checkout.
