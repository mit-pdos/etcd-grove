/-
`semver.Version`'s decidable equality (derived: its six fields), in a module of its own so that the
server's `schema` fact (`etcdserver/Base.lean`, `schemaChanges`' map type; b1-schema, 2026-12-04) can name
it without importing `MapKey.lean`'s specs (which reach the server's own modules).
-/
module

public import GeneratedProof.github_com.Masterminds.semver.v3

@[expose] public section

noncomputable section

namespace Perennial

deriving instance DecidableEq for github_com.Masterminds.semver.v3.Version

end Perennial
