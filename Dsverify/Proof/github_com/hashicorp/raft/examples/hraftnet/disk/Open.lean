/-
(hraft_robust R3) The proof of `disk.Open`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.Open
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.BootLemmas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.raftFile
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.Disk__decode
public import Dsverify.Spec.github_com.mit_pdos.etcd_grove.examples.lib.durable.Read

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section sec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]
variable [dur_sem : github_com.mit_pdos.etcd_grove.examples.lib.durable.Assumptions]

open github_com.hashicorp.raft proto github_com.hashicorp.raft.examples.hraftnet.disk EtcdGrove

set_option goose.wp.extras true

theorem github_com.hashicorp.raft.examples.hraftnet.disk.Open.wp_proof
    (wp_raftFile : github_com.hashicorp.raft.examples.hraftnet.disk.raftFile.spec (GF := GF) (hG := hG))
    (wp_decode : github_com.hashicorp.raft.examples.hraftnet.disk.Disk.decode.spec (GF := GF) (hG := hG))
    (wp_Read : github_com.mit_pdos.etcd_grove.examples.lib.durable.Read.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.examples.hraftnet.disk.Open.spec (GF := GF) (hG := hG) := by
  intro g qc dir Wl Ws Wf I hf hname hok
  iintro %Φ #Hpkg #Hos #Hsh #Hdi #Hinv Hrec Hdh Hcp HΦ
  ihave #Hdur : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.durable $$ []
  · iPkgInit
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_raftFile
  rw [← hname]
  wp_bind (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.durable.Read)) _)
  -- the read, through the invariant: the file holds the record's image, unless the generation crashed
  iapply (wp_wand_r (Φ := fun w => iprop(∃ s : DurFs.DurSt, ⌜w = DurFs.readRes s.cur⌝ ∗
    (⌜s.cur = some (encImg I)⌝ ∨ crashed) ∗ DurFs.durHandle g.γd g.f g.R ∗
    Fs.osCallPerm (Fs.callKey g.R g.f.d) qc ∗ ghostVar g.γw (1 : Qp).half ((I, W64 0, DiskWin.idle) : DiskRec))))
  isplitl [Hrec Hdh Hcp]
  · iapply (wp_Read g.γd g.f g.R qc hf) $$ Hdur Hos Hsh Hdi Hdh Hcp
    iauintro
    unfold atomic_acc
    iunfold diskInv at Hinv
    imod inv_acc (E := DurFs.durAuMask) diskN_sub_durAu $$ Hinv with ⟨Hi, Hclose⟩
    iunfold diskBody at Hi
    imod later_exists_except0 $$ Hi with ⟨%I0, Hi⟩
    imod later_exists_except0 $$ Hi with ⟨%stg0, Hi⟩
    imod later_exists_except0 $$ Hi with ⟨%w0, Hi⟩
    imod later_exists_except0 $$ Hi with ⟨%s0, Hi⟩
    icases Hi with ⟨Hds, Hrec0, Hb⟩
    imod Hds
    imod Hrec0
    ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hrec Hrec0
    simp only [Prod.mk.injEq] at Hag
    obtain ⟨rfl, rfl, rfl⟩ := Hag
    ihave Hb2 : iprop(◇ ((⌜s0.cur = some (encImg I)⌝ ∨ crashed) ∗
        ▷ ((ghostVar g.γl (1 : Qp).half (I.absL (W64 0)) ∗ ghostVar g.γs (1 : Qp).half I.absS ∗ ⌜I.Ok⌝ ∗
          diskWinRes Wl Ws Wf I (W64 0) s0 DiskWin.idle) ∨ crashed ∗ token g.γk))) $$ [Hb]
    · icases later_or.1 $$ Hb with (Hb | Hb)
      · icases Hb with ⟨Hl, Hs, Hok, Hw⟩
        simp only [diskWinRes]
        imod Hw with %Hw
        imodintro
        isplitr
        · ileft; ipureintro; rw [Hw]
        · inext; ileft; iframe; ipureintro; exact Hw
      · icases Hb with ⟨Hc, Htk⟩
        imod Hc with #Hc
        imodintro
        isplitr
        · iright; iexact Hc
        · inext; iright; iframe; iframe #
    imod Hb2 with ⟨#Hfact, Hb⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑diskN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists s0
    iframe Hds
    isplit
    · iintro Hds
      imod Hclose2 with -
      imod Hclose $$ [Hds Hrec0 Hb] with -
      · inext; iunfold diskBody; iexists I, W64 0, DiskWin.idle, s0; iframe
      imodintro
      iframe
    · iintro Hds
      imod Hclose2 with -
      imod Hclose $$ [Hds Hrec0 Hb] with -
      · inext; iunfold diskBody; iexists I, W64 0, DiskWin.idle, s0; iframe
      imodintro
      iintro Hdh Hcp
      iexists s0
      iframe; iframe #
      ipureintro; rfl
  iintro %w ⟨%s, %Hw, #Hfact, Hdh, Hcp, Hrec⟩
  subst Hw
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  icases Hfact with (%Hs | #Hc)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  imodintro
  iframe Hnc
  rw [Hs]
  try wp_auto
  simp only [Option.isSome_some, Bool.not_true]
  try wp_auto
  wp_apply wp_raftFile
  rw [← hname]
  try wp_auto
  wp_apply (wp_string_to_bytes (encImg I)) as %b ⟨Hb, -⟩
  ihave >#Hb := ownSlice_persist b _ _ $$ Hb
  iStructNamed «$r0»
  iapply wp_fupd
  wp_apply (wp_decode «$r0_ptr» b I hok) $$ [ents keys vals ikeys ivals staged commit] as Hmem
  · iunfold diskMem0; iframe; iframe #
  imod sync.init_Mutex (diskLockInv g «$r0_ptr») ⊤ «$v0_ptr» $$ [«$v0»] [Hmem Hrec Hdh Hcp] with #Hmu
  · iexact «$v0»
  · inext; iunfold diskLockInv; iexists I, W64 0, qc; iframe; ipureintro; exact hok
  ipersist mu
  ipersist file
  try wp_auto
  imodintro
  iapply HΦ $$ %«$r0_ptr» []
  iunfold isDisk; iexists «$v0_ptr»; iframe #; ipureintro; exact hf

end sec

end Perennial
