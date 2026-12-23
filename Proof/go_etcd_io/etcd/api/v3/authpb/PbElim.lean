/-
**The elimination laws of `authpb`'s decoded messages** (#37 IRR step 2a-ii, laws first, 2026-12-05,
pb37-h-irrlaws): a decoded `UserAddOptions` or `Permission` is its struct, owned, with its `bytes` fields' and unknown
fields' contents (what the auth store's freeze laws, `auth.userOptsIs_freeze` and `auth.ownPermW_freeze`, take).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptions
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermission

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **A decoded `UserAddOptions` is its struct**, owned, with its unknown fields. -/
theorem userAddOptsDecSt_elim (l : Loc) (c : UserAddOptsC) :
    userAddOptsDecSt (GF := GF) l c ⊢ ∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (uf : GoSlice)
      (sc : w32), l ↦ ({
        state' := st, NoPassword' := c.noPassword, unknownFields' := uf, sizeCache' := sc } :
        authpb.UserAddOptions) ∗ uf ↦* c.uf := by
  unfold userAddOptsDecSt
  iintro ⟨%v, Hl, %hv, Hu, -⟩
  rcases v with ⟨st, np, uf, sc⟩
  simp only at hv ⊢
  subst hv
  iexists st, uf, sc
  iframe

open Iris.ProofMode in
/-- **A decoded `Permission` is its struct**, owned, with its `bytes` fields and its unknown fields. -/
theorem permDecSt_elim (l : Loc) (c : PermC) :
    permDecSt (GF := GF) l c ⊢ ∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (k re uf : GoSlice)
      (sc : w32), l ↦ ({
        state' := st, PermType' := c.permType, Key' := k, RangeEnd' := re, unknownFields' := uf,
        sizeCache' := sc } : authpb.Permission) ∗ k ↦* c.key ∗ re ↦* c.rangeEnd ∗ uf ↦* c.uf := by
  unfold permDecSt
  iintro ⟨%v, Hl, Hk, Hre, %hv, Hu, -⟩
  rcases v with ⟨st, pt, k, re, uf, sc⟩
  obtain ⟨hv, -⟩ := hv
  simp only at hv ⊢
  subst hv
  iexists st, k, re, uf, sc
  iframe

end laws

end EtcdPb
end EtcdGrove
end Perennial
