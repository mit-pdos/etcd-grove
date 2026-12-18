/-
`DB.Path` (bbolt, `db.go:164`): returns `db.path`, the path the database was opened at (`Open` stores
`db.file.Name()`, its `path` argument for the default `OpenFile`; `close` clears it). Its spec in bbolt's API
(2026-12-18, #92 landing 2a: the backend's defragmentation reads `b.db.Path()`, `backend.go:518,659,721`).
Proof: `Proof/go_etcd_io/bbolt/DB__Path.lean`. Lean-first (no Rocq counterpart; SpecPlan's `DB.Path.spec`
takes a share of an opened right, here the closer token).
-/
module

public import Spec.go_etcd_io.bbolt.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`db.Path()`**: the path the database was opened at, `γ.path` (`Open.spec`'s post: `γ.path = d/b`).
The caller holds a share `q` of the closer token (so no `Close`, which needs all of it, clears the field under
it; the share holds `q/2` of the field, `boltCloserQ`), given back. (2026-12-18, #92 landing 2a-bis, gap 6:
any share, until then the whole token, `boltCloser = boltCloserQ γ 1`.) A plain triple, not an atomic accessor:
the field's load is Perennial's non-atomic read (`StartRead`, then `FinishRead`), so the share is held across
two steps and cannot be taken from an invariant for one; a client keeping the share in an invariant lends it out
for the call. -/
abbrev DB.Path.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (db : Loc) (γ : BoltName) (q : Qp),
  {{ isBolt (GF := GF) db γ ∗ boltCloserQ γ q }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"Path")) (Val #()))
  {{ RET #γ.path; boltCloserQ γ q }}

end spec

end bbolt
end EtcdGrove
end Perennial
