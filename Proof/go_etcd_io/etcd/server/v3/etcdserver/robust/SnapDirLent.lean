/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, MR11 item 5; branch `robust-scaffold-restcrash/2026-12-09`, not for landing alone).** The
removal counter's ghost step for the data store's snapshot take (MR11 item 5; the lent mark of "taking j" dropped, the
custody question open with the coordinator, 2026-12-09):

* `dataFloorA_raise`: the floor and the counter raised together (the counter past `j` needs the floor at `j`), giving
  the removal fact's lower bound (`dataRmAdvance`'s ghost step).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode

section floor
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The floor and the removal counter raised together** (`dataRmAdvance`'s ghost step): the floor to `x'` and the
counter past `j` (at most `x' + 1`, since `j ≤ x'`), with the counter's lower bound past `j` (the removal fact). -/
theorem dataFloorA_raise (c : DataN) (x x' : Nat) (j : w64) (hx : x ≤ x') (hj : uint.nat j ≤ x') :
    ⊢ dataFloorA c x ==∗ dataFloorA c x' ∗ monoNatLbOwn c.γrm (uint.nat j + 1) := by
  unfold dataFloorA
  iintro ⟨Hix, %n, Hn, %hn⟩
  imod mono_nat_own_update (GF := GF) x' hx $$ Hix with ⟨Hix, -⟩
  imod mono_nat_own_update (GF := GF) (max n (uint.nat j + 1)) (Nat.le_max_left _ _) $$ Hn with ⟨Hn, Hlb⟩
  ihave Hlb := monoNatLbOwn_le (GF := GF) (uint.nat j + 1) (Nat.le_max_right _ _) $$ Hlb
  imodintro
  iframe Hix Hlb
  iexists (max n (uint.nat j + 1))
  iframe Hn
  ipureintro; omega

end floor

end Robust
end EtcdGrove
end Perennial
