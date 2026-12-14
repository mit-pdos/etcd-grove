/- I-S, I-L. A successful snapshot open returns the retirement of the
outgoing writer in its file receipt. The apply thread can withdraw the
old observer before SetBackend and still use the entire open receipt
to install the new writer. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend storage
open Perennial.EtcdGrove.Robust (atCtxD)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

section receipt
variable [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The open operation has committed the replacement when it supplies Qo.
The outgoing guard and the new running pin stay with that receipt. -/
theorem selectedOpenQo_retired (L : GooseLocalGS GF) (g : DataGB) (γf : GName)
    (WLb : Nat → IProp GF) (γt γc ρ ρ0 : GName) (γ : ApplyNames) (J : Ino)
    (u : Nat) (path : GoString) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    ∀ y, selectedOpenQo L g γf WLb γt γc ρ ρ0 γ J u path y ⊢ srvRetired ρ0 := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro y
  unfold selectedOpenQo
  iintro ⟨-, Hret, -⟩
  iexact Hret

end receipt

section opened
variable [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- Project retirement at the same inode at which the crash-mode open succeeded. -/
theorem openOutM_retired (path : GoString) (γB : BNames) (P : BParams)
    (W Pk : BNames → IProp GF) (noFsync : Bool)
    (Qo : Option (Nat × Nat × Ino) × Ino → IProp GF) (i : Ino) (bm : BModeF .hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (ρ0 : GName) (hbm : (bm.at i).tagOf = some i) (hret : ∀ y, Qo y ⊢ srvRetired ρ0) :
    openOutM path γB P W Pk noFsync Qo i bm Pr Hk ⊢
      srvRetired ρ0 ∗ openOutM path γB P W Pk noFsync Qo i bm Pr Hk := by
  cases bm with
  | plain => cases hbm
  | crash =>
    simp only [openOutM]
    iintro ⟨Hc, ⟨%oc, Ho⟩, Hd⟩
    ihave #Hret : srvRetired ρ0 $$ [Ho]
    · iapply hret (oc, i) $$ Ho
    iframe Hret Hc Hd
    iexists oc; iexact Ho

/-- The held writer can differ from the lock resource at this same point. -/
theorem openOutMH_retired (path : GoString) (γB : BNames) (P : BParams)
    (W Pk Pkh : BNames → IProp GF) (noFsync : Bool)
    (Qo : Option (Nat × Nat × Ino) × Ino → IProp GF) (i : Ino) (bm : BModeF .hasLC GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (ρ0 : GName) (hbm : (bm.at i).tagOf = some i) (hret : ∀ y, Qo y ⊢ srvRetired ρ0) :
    openOutMH path γB P W Pk Pkh noFsync Qo i bm Pr Hk ⊢
      srvRetired ρ0 ∗ openOutMH path γB P W Pk Pkh noFsync Qo i bm Pr Hk := by
  cases bm with
  | plain => cases hbm
  | crash =>
    simp only [openOutMH]
    iintro ⟨Hc, ⟨%oc, Ho⟩, Hd⟩
    ihave #Hret : srvRetired ρ0 $$ [Ho]
    · iapply hret (oc, i) $$ Ho
    iframe Hret Hc Hd
    iexists oc; iexact Ho

end opened
end Perennial.EtcdGrove.etcd_dist.Skel
