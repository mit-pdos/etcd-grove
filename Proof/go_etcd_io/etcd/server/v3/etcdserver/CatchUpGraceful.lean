/-
`bootstrappedWAL.catchUpWithBackend.spec` at a backend that is not ahead of the WAL (M5 bootfix step 3, 2026-12-10):
the no-write triple the restart callers took before the spec's write path (ledger 2026-12-10, "`catchUpWithBackend.spec`
restated"), derived from the spec with `CIf m := ⌜m.1 ≤ hs.Commit⌝`, no frame and the write kit by contradiction.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedWAL__catchUpWithBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`bwal.catchUpWithBackend(cfg, be)` when the backend is not ahead of the WAL**: every state of the view, opened
at `E`, has a consistent index at most `hs`'s commit, so it returns `nil` and writes nothing (branch 1 of the spec;
the others contradict the bound). `a`, `inj`: any WAL area (the write kit is never asked for). -/
theorem bootstrappedWAL.catchUpWithBackend.spec_le (hCU : bootstrappedWAL.catchUpWithBackend.spec (GF := GF) (hG := hG))
    (a : WalA GF) (inj : go.BasicIntoValInj)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (w : Loc) (bw : bootstrappedWAL)
    (hs : HardStateM) (be : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        w ↦ bw ∗ hsOpt bw.st' hs ∗ isMetaBackend be E View RT BL ∗ RT ∗
        □ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ ⌜uint.nat m.1 ≤ uint.nat hs.Commit'⌝ ∗ (View m ={E,⊤}=∗ True)) }}
      (App (App (Val (w @!! go.GoType.PointerType bootstrappedWAL.ty @!! go!"catchUpWithBackend")) (Val #cfg))
        (Val #be))
    {{ RET #(GoInterface.nil); w ↦ bw ∗ hsOpt bw.st' hs ∗ RT }} := by
  iintro %Φ ⟨#Hpkg, Hw, #Hst, #Hbe, HRT, #Hacc⟩ HΦ
  iapply (hCU cfg w bw hs be E View RT BL (fun _ => iprop(True))
    (fun m => iprop(⌜uint.nat m.1 ≤ uint.nat hs.Commit'⌝)) a inj ⟨0, 0, 0⟩ (DFrac.own 1) none [] [] iprop(True)
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ => iprop(True)) (fun _ _ _ _ _ => iprop(True)))
    $$ [Hw HRT] [HΦ]
  · iframe Hpkg Hw Hst Hbe HRT
    isplitr
    · iintro !>
      iapply readCIAU_of_le E View hs.Commit' $$ Hacc
    isplitr
    · iintro !> %m #Hm %hm
      icases Hm with %hle
      exfalso
      omega
    isplitr
    · itrivial
    iintro - %ci %ciTerm %rt #Hc - %hc
    icases Hc with %hle
    exfalso
    simp only at hle
    omega
  inext
  iintro %err ⟨HRT, Hp⟩
  icases Hp with (⟨%herr, Hw, -, -, -⟩ | ⟨-, -, -, -, %m, #Hm, %hm⟩ | ⟨-, %ci, %ciTerm, %rt, #Hc, -, %hc, -⟩)
  · subst herr
    iapply HΦ
    iframe Hw Hst HRT
  · icases Hm with %hle
    exfalso
    omega
  · icases Hc with %hle
    exfalso
    simp only at hle
    omega

end lemmas

end EtcdGrove
end Perennial
