/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/serverVersionAdapter__LinearizableReadNotify.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__LinearizableReadNotify
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LinearizableReadNotify

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem serverVersionAdapter.LinearizableReadNotify.wp_proof
    (hLRN : EtcdServer.LinearizableReadNotify.spec (GF := GF) (hG := hG)) :
    serverVersionAdapter.LinearizableReadNotify.spec (GF := GF) (hG := hG) := by
  intro va s γr ctx cd
  wp_start as ⟨#Hva, ⟨%rd, #Hrd, #Hrn⟩, Hrr, #Hctx⟩
  iunfold srvReadReader at Hrr
  icases Hrr with ⟨%rd', #Hrd', Hrr⟩
  ihave %heq := typedPointsto_agree_wand _ _ _ _ _ $$ Hrd Hrd'
  subst heq
  -- a read that asks for nothing: the committed index at least `0`, the read's predicate `True`
  iapply fupd_wp
  imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #Hlb
  imod saved_pred_alloc (fun (_ : List EntryModel) => (iprop(True) : IProp GF)) DFrac.discard
    DFrac.valid_discard with ⟨%g, #Hg⟩
  imodintro
  rw [method_unfold (t := go.GoType.PointerType serverVersionAdapter.ty) (m := go!"LinearizableReadNotify")]
  wp_auto
  wp_apply hLRN s rd γr ctx cd (W64 0) g (fun _ => iprop(True)) $$ [Hrr] as %err ⟨Hrr, #Hae, -, -⟩
  · iframe #; iframe Hrr
    isplitl
    · iapply committedAtLeast_of_lb
      iExactEq Hlb; rfl
    · unfold kvDep; iright; ipureintro; rfl
  (try wp_auto)
  iapply HΦ
  iframe Hae
  iunfold srvReadReader
  iexists rd
  iframe Hrd Hrr

end proof

end EtcdGrove
end Perennial
