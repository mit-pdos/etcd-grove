/-
(hraft_robust R3) The proof of `disk.OpenSnaps` (`snap.go`), as `examples/snapstore`'s.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.OpenSnaps
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.snapFile
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.disk.Snaps__decode
public import Dsverify.Spec.github_com.mit_pdos.etcd_grove.examples.lib.durable.Read
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SnapCrash

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]
variable [dur_sem : github_com.mit_pdos.etcd_grove.examples.lib.durable.Assumptions]

open github_com.hashicorp.raft proto github_com.hashicorp.raft.examples.hraftnet.disk EtcdGrove

set_option goose.wp.extras true

theorem github_com.hashicorp.raft.examples.hraftnet.disk.OpenSnaps.wp_proof
    (wp_snapFile : github_com.hashicorp.raft.examples.hraftnet.disk.snapFile.spec (GF := GF) (hG := hG))
    (wp_decode : github_com.hashicorp.raft.examples.hraftnet.disk.Snaps.decode.spec (GF := GF) (hG := hG))
    (wp_Read : github_com.mit_pdos.etcd_grove.examples.lib.durable.Read.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.examples.hraftnet.disk.OpenSnaps.spec (GF := GF) (hG := hG) := by
  intro γd f R qc dir Qc Wf v hf hname
  iintro %Φ #Hpkg #Hos #Hsh #Hdi Hdh Hcp HAU
  ihave #Hdur : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.durable $$ []
  · iPkgInit
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_snapFile
  rw [← hname]
  wp_bind (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.durable.Read)) _)
  -- the read: the caller's first atomic update, its state unchanged; its commit gives the image and the boot's
  iapply (wp_wand_r (Φ := fun w => iprop(∃ S : SnapImg, ⌜S.Ok ∧ v = some (encSnap S) ∧
      w = DurFs.readRes (some (encSnap S))⌝ ∗
    AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) γd s ∗ ⌜s = ⟨v, none⟩⌝ }> @ ⊤, ∅
      <{ ∀∀ (g : SnapGen) (lat' : SnapLatest), ⌜g.γd = γd ∧ g.f = f ∧ g.R = R⌝ ∗ snapsInv g Qc Wf ∗
          token g.γk ∗ snapsOwn g lat' ∗
          ∃ (S : SnapImg) (svs' : List Server), ⌜S.Ok ∧ v = some (encSnap S) ∧ latMatch lat' S.latest svs'⌝ ∗
            latSrvs lat' svs',
        COMM (∀ s : Loc, isSnaps g s Qc Wf -∗ Φ (PairV #s #interface.nil)) }> ∗
    DurFs.durHandle γd f R ∗ Fs.osCallPerm (Fs.callKey R f.d) qc)))
  isplitl [HAU Hdh Hcp]
  · iapply (wp_Read γd f R qc hf) $$ Hdur Hos Hsh Hdi Hdh Hcp
    iauintro
    unfold atomic_acc
    ihave Hacc := aupd_aacc $$ HAU
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%s, ⟨Hds, %Hs⟩, Hucl⟩
    obtain ⟨rfl, S, hok, hv⟩ := Hs
    imodintro
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists ⟨v, none⟩
    iframe Hds
    isplit
    · iintro Hds
      icases Hucl with ⟨Habort, -⟩
      iapply Habort
      iframe
      ipureintro; exact ⟨rfl, S, hok, hv⟩
    · iintro Hds
      icases Hucl with ⟨-, Hcommit⟩
      imod Hcommit $$ Hds with HB
      imodintro
      iintro Hdh Hcp
      iexists S
      iframe
      ipureintro; exact ⟨hok, hv, by rw [hv]⟩
  iintro %w ⟨%S, %HS, HB, Hdh, Hcp⟩
  obtain ⟨hok, rfl, rfl⟩ := HS
  try wp_auto
  simp only [Option.isSome_some, Bool.not_true]
  try wp_auto
  wp_apply wp_snapFile
  rw [← hname]
  try wp_auto
  wp_apply (wp_string_to_bytes (encSnap S)) as %b ⟨Hb, -⟩
  ihave >#Hb := ownSlice_persist b _ _ $$ Hb
  iStructNamed «$r0»
  iapply wp_fupd
  wp_apply (wp_decode «$r0_ptr» b S hok) $$ [has meta' data nextID] as Hmem
  · iframe #; iunfold snapsMem0; iexists zeroValDef, slice.nil, W64 0; iframe; ipureintro; rfl
  icases snapsMem_at _ _ $$ Hmem with ⟨%has, %mv, %dt, Hmem⟩
  icases snapMem_lat _ _ _ _ _ $$ Hmem with ⟨Hmem, #Hr, %Hmv⟩
  -- the boot: the caller's second atomic update hands over the state, the invariant is allocated over it
  ihave Hboot : iprop(|={⊤}=> ∃ g : SnapGen, ⌜g.γd = γd ∧ g.f = f ∧ g.R = R⌝ ∗ snapsInv g Qc Wf ∗
      ghostVar g.γw (1 : Qp).half ((latOfMem S.latest mv, S.latest, SnapWin.idle) : SnapRec) ∗
      (∀ s : Loc, isSnaps g s Qc Wf -∗ Φ (PairV #s #interface.nil))) $$ [HB]
  · ihave Hacc := aupd_aacc $$ HB
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%s, ⟨Hds, %Hs⟩, Hucl⟩
    subst Hs
    imod (snap_boot γd f R Qc Wf S hok (latOfMem S.latest mv) ∅) $$ Hds Hr with ⟨%g, %Hg, #Hinv, Htk, Hl, Hrec⟩
    icases Hucl with ⟨-, Hcommit⟩
    imod Hcommit $$ %g %(latOfMem S.latest mv) [Htk Hl] with HΦ
    · isplitr
      · ipureintro; exact Hg
      isplitr
      · iexact Hinv
      iframe Htk Hl
      icases latMatch_of_rep _ _ $$ Hr with ⟨%svs', %hmt, #Hsv⟩
      iexists S, svs'
      iframe #
      ipureintro; exact ⟨hok, rfl, hmt⟩
    imodintro
    iexists g
    iframe HΦ Hrec Hinv
    ipureintro; exact Hg
  imod Hboot with ⟨%g, %Hg, #Hinv, Hrec, HΦ⟩
  obtain ⟨hgd, hgf, hgR⟩ := Hg
  subst hgd hgf hgR
  imod sync.init_Mutex (snapsLockInv g «$r0_ptr») ⊤ «$v0_ptr» $$ [«$v0»] [Hmem Hrec Hdh Hcp] with #Hmu
  · iexact «$v0»
  · inext; iunfold snapsLockInv; iexists latOfMem S.latest mv, S.latest, S.nextID, has, mv, dt, qc
    iframe; iframe #; ipureintro; exact Hmv
  ipersist mu
  ipersist file
  try wp_auto
  imodintro
  iapply HΦ $$ %«$r0_ptr»
  iunfold isSnaps; iexists «$v0_ptr»; iframe #; ipureintro; exact hf

end proof

end Perennial
