/-
**`sortNamesOk` from the packages' facts** (kvscw-tw20, #84, 2026-12-06). Lean-first (no Rocq
counterpart).

`sortNamesOk` (`InvKVConn.lean`), what the client's sorted gets take: `etcdserverpb`'s two sort
enumerations' name maps (its fact, `etcdserverpbInit`) and `rpctypes.ErrInvalidSortOption`, the error
`kv.Do` returns for a sort option out of their range (`rpctypesInit`'s last conjunct since this date:
`Error(ErrGRPCInvalidSortOption)`, an `EtcdError` that grpc's `status` accepts, which `rpctypes`'
translated initializer proves). It is a client error under `errors.As`'s target (`clientErr`:
`EtcdError` is a leaf, of a client error type), and no `*errors.errorString` (`errCellOk`). Until
this date a premise of every result whose client sorts (no package fact gave the error's part).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.ClientErr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`sortNamesOk` from `etcdserverpb`'s and `rpctypes`' facts**, under `errors.As`'s target (see
the file header). -/
theorem sortNamesOk_of_init
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes ⊢
      sortNamesOk := by
  iintro ⟨#Hpb, #Hrpc⟩
  ihave Hpi : (etcdserverpbInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpb
  icases Hpi with ⟨#Hso, #Hst, -, -⟩
  ihave Hri : (rpctypesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hrpc
  icases Hri with ⟨-, -, -, -, %Hty, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨%x, #Hx, #Hs⟩, -⟩⟩
  unfold sortNamesOk
  isplitl []
  · iexists interface.mkOk go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty #x
    iframe Hx Hs
    isplitl []
    · ipureintro
      refine ⟨by simp [interface.mkOk], hAs, fun ii h => ?_⟩
      cases h
      exact ⟨Hty.1 #x, rpctypes_etcdError_asTypeTyped x, by simp [clientErrTys]⟩
    · iapply errCellOk_of_ty
      unfold go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty; simp
  isplitl []
  · iexact Hso
  · iexact Hst

end proof

end EtcdGrove
end Perennial
