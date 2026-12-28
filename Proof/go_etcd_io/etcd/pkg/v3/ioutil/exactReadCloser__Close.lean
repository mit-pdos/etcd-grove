/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/ioutil/exactReadCloser__Close.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.ioutil.exactReadCloser__Close
public import Perennial.Spec.sync.atomic.Int64__Load

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

theorem ioutil.exactReadCloser.Close.wp_proof
    (hLoad : _root_.Perennial.sync.atomic.Int64.Load.spec (GF := GF) (hG := hG)) :
    ioutil.exactReadCloser.Close.spec (GF := GF) (hG := hG) := by
  intro l ri total γ
  wp_start as ⟨#Hl, #Hcl⟩
  iunfold ioutil.isExact at Hl
  icases Hl with ⟨#Hrc, #Htot, #Hinv⟩
  ihave Hi : (ioutil.ioutilInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, #Hshort⟩
  iunfold _root_.Perennial.errors.newVar at Hshort
  icases Hshort with ⟨%x, #Hsg, -, -⟩
  iunfold io.rcCloseOk at Hcl
  icases Hcl with ⟨%ri', %hri, #Hcl⟩
  cases hri
  wp_auto
  wp_apply Hcl as %err %herr
  subst herr
  wp_auto
  wp_apply_core hLoad _ (DFrac.own 1) $$ [] [-]
  · iPkgInit
  iinv Hinv with ⟨%v, >Ha, >Hg⟩ Hclose
  all_goals (try exact (fun _ _ => CoPset.mem_full))
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑ioutil.exactN from Std.LawfulSet.empty_subset)
  iintro Hcl2
  inext
  iexists _
  iframe Ha
  iintro Ha
  imod Hcl2 with -
  imod Hclose $$ [Ha Hg] with -
  · inext; iexists _; iframe Ha Hg
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    unfold ioutil.exactCloseErr
    iright; iexact Hsg
  · iapply HΦ
    unfold ioutil.exactCloseErr
    ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
