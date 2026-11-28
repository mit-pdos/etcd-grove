/-
(hraft_robust R6) **A generation's boot** (`rg_boot`, before its WP): `durable`'s boot of the data directory's
three files on their own names (`durBootOnly`), raft's crash-state names (`durNames_alloc`), the boot phase's
`dghostVar` at `0`, the stores' `Wf` tokens and the crash wand's token, the phase's ghost variable at `pre`, and the
generation's invariant `rgInv` at `pre` with the durable phase (`rsrvDur`) moved in.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Fs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.disk
open EtcdGrove Fs DurFs

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

/-- `rgInv`'s body. -/
def rgBody (K : HK GF) (j : Nat) (rg : RG) : IProp GF :=
  iprop((∃ (sn : DurFs.DurSt) (ph : RPh), DurFs.durSt rg.dn0 sn ∗ ghostVar rg.γph (1 : Qp).half ph ∗
      phRes K j rg sn ph) ∨
    crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token rg.γk)

theorem rgInv_eq (K : HK GF) (j : Nat) (rg : RG) : rgInv K j rg = inv rgN (rgBody K j rg) := rfl

/-- The durable phase, moved into the phase `pre` at the marker's state `⟨vn, none⟩`. -/
theorem rsrvDur_pre (K : HK GF) (j : Nat) (rg : RG) (vr vs vn : Option GoString) :
    DurFs.durSt rg.dr ⟨vr, none⟩ ∗ DurFs.durSt rg.ds ⟨vs, none⟩ ∗ rsrvDur K j vr vs vn ⊢
      phRes K j rg ⟨vn, none⟩ .pre := by
  iintro ⟨Hr, Hs, Hd⟩
  unfold phRes
  iexists ⟨vr, none⟩, ⟨vs, none⟩
  iframe Hr Hs
  isplitl []
  · ipureintro; exact ⟨rfl, rfl⟩
  unfold rsrvDur
  icases Hd with (⟨%h, HU⟩ | ⟨%n, %h, HM⟩)
  · ileft; iframe HU; ipureintro; exact ⟨h, fun v hv => by cases hv⟩
  · iright; iexists n; iframe HM; ipureintro; exact ⟨h, rfl⟩

/-- **The boot** (see the file header). -/
theorem rg_boot (K : HK GF) (j : Nat) :
    rsrvGen K j ⊢ |={⊤}=> ∃ rg : RG, srvShareP K j ∗ rgInv K j rg ∗ rgMain rg ∗ rgKeep K j rg := by
  iintro Hg
  unfold rsrvGen fileGen
  icases Hg with ⟨#Hsp, %R, %J, %V, %vr, %vs, %vn, %hV, #Hos, #Hsh, Hcp, ⟨Hnr, Hfr, Htr⟩, ⟨Hns, Hfs, Hts⟩,
    ⟨Hnn, Hfn, Htn⟩, Hdur⟩
  obtain ⟨hV, hR, hr⟩ := hV
  have hE : ↑Fs.osShN ⊆ (⊤ : CoPset) := fun _ _ => CoPset.mem_full
  imod DurFs.durBootOnly hG.goose_localGS (fRaft J) R V vr ⊤ hV hr hE $$ Hsh Hnr Hfr Htr
    with ⟨%dr, #Hdir, Hdhr, Hdsr, Hdcr⟩
  imod DurFs.durBootOnly hG.goose_localGS (fSnap J) R V vs ⊤ hV hr hE $$ Hsh Hns Hfs Hts
    with ⟨%ds, #Hdis, Hdhs, Hdss, Hdcs⟩
  imod DurFs.durBootOnly hG.goose_localGS (fN0 J) R V vn ⊤ hV hr hE $$ Hsh Hnn Hfn Htn
    with ⟨%dn0, #Hdin, Hdhn, Hdsn, Hdcn⟩
  imod durNames_alloc (GF := GF) with ⟨%dn, Hdn⟩
  imod dghostVar_alloc (GF := GF) (0 : Nat) with ⟨%γb, Hb⟩
  imod token_alloc (GF := GF) with ⟨%γF, HF⟩
  imod token_alloc (GF := GF) with ⟨%γFs, HFs⟩
  imod token_alloc (GF := GF) with ⟨%γk, Hk⟩
  imod ghostVar_alloc (GF := GF) RPh.pre with ⟨%γph, Hph⟩
  icases (ghostVar_split_half (GF := GF) γph 1 RPh.pre).1 $$ Hph with ⟨Hph1, Hph2⟩
  imod inv_alloc rgN ⊤ (rgBody K j ⟨R, J, dr, ds, dn0, dn, γb, γF, γFs, γph, γk⟩)
    $$ [Hdsr Hdss Hdsn Hph1 Hdur] with #Hinv
  · inext
    unfold rgBody
    ileft
    iexists ⟨vn, none⟩, .pre
    iframe Hdsn Hph1
    iapply rsrvDur_pre K j ⟨R, J, dr, ds, dn0, dn, γb, γF, γFs, γph, γk⟩ vr vs vn
    iframe Hdsr Hdss Hdur
  imodintro
  iexists ⟨R, J, dr, ds, dn0, dn, γb, γF, γFs, γph, γk⟩
  iframe Hsp
  rw [rgInv_eq]
  iframe Hinv
  have hok := rFiles_ok hR hr
  isplitl [Hcp Hdhr Hdhs Hdhn Hdn Hb HF HFs Hph2]
  · unfold rgMain rgPh
    iframe Hos Hsh Hcp Hdir Hdhr Hdis Hdhs Hdin Hdhn Hdn Hb HF HFs Hph2
    ipureintro; exact ⟨hR, hr, hok⟩
  · unfold rgKeep
    rw [rgInv_eq]
    iframe Hinv Hk Hdir Hdcr Hdis Hdcs Hdin Hdcn Hsh
    ipureintro; exact ⟨hR, hr⟩

end boot

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
