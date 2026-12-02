/-
(hraft_robust R6) **`rserver.ServerR`'s ghost steps** on the generation's invariant `rgInv` (BootDefs.lean), which
the main goroutine moves through its phases:
* `rg_readN0_au`: `readN0`'s atomic update; its commit moves `pre` to `unm` (no marker) or, on a marker of size `n`,
  boots the disk at `dir/raft`'s image and moves `pre` to `rstd n g v`;
* `claim_pkg_E`: `claim_pkg` inside a mask holding the draw's invariant (`rgInv` open).
In an update without `notCrashed` the phase may be on its crashed side (`rgCr`): the main goroutine then gets
`crashed`, which it refutes at its next step (`wp_ncfupd`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Stores
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.BootLemmas
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SnapLemmas
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Vacant

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.disk
open github_com.hashicorp.raft.examples.hraftnet.service EtcdGrove

set_option maxRecDepth 100000 in
/-- The generation's invariant is open inside `durable`'s atomic updates. -/
theorem rgN_sub_durAu : (↑rgN : CoPset) ⊆ DurFs.durAuMask := by
  intro x hx
  unfold rgN at hx
  have h1 := mask_ndot_ne' nroot "hraftrgen" "osfs" (by decide) x hx
  have h2 := mask_ndot_ne' nroot "hraftrgen" "osfsShared" (by decide) x hx
  have h3 := mask_ndot_ne' nroot "hraftrgen" "durable" (by decide) x hx
  rw [Std.LawfulSet.mem_diff] at h1 h2 h3
  unfold DurFs.durAuMask Fs.osAuMask
  rw [Std.LawfulSet.mem_diff, Std.LawfulSet.mem_diff, Std.LawfulSet.mem_diff]
  exact ⟨⟨⟨CoPset.mem_full, h1.2⟩, h2.2⟩, h3.2⟩

/-! ## `dir/snap`'s encoding is injective on well-formed images (`rg_opensnaps_au`: the image a restart's
`rstd` phase recorded is the one `OpenSnaps` decodes) -/

theorem encU64_inj {x y : w64} (h : encU64 x = encU64 y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 := congrArg (fun l => l[j / 8]?) h
  simp only [encU64_getElem? _ _ (by omega : j / 8 < 8), Option.some.injEq, W8_uint_Z] at h1
  have h2 := congrArg (fun b => BitVec.getLsbD b (j % 8)) h1
  have h3 : (W64 (8 * ((j / 8 : Nat) : Int))).toNat = 8 * (j / 8) := by simp [W64]; omega
  simp only [BitVec.ushiftRight_eq', h3, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] at h2
  have h4 : 8 * (j / 8) + j % 8 = j := by omega
  simpa [show j % 8 < 8 by omega, h4] using h2

theorem encU64_app {x y : w64} {r r' : List w8} (h : encU64 x ++ r = encU64 y ++ r') : x = y ∧ r = r' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [encU64_length, encU64_length])
  exact ⟨encU64_inj h1, h2⟩

theorem encBytes_app {s t r r' : List w8} (hs : s.length < 2 ^ 63) (ht : t.length < 2 ^ 63)
    (h : encBytes s ++ r = encBytes t ++ r') : s = t ∧ r = r' := by
  unfold encBytes at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := encU64_app h
  have hl : s.length = t.length := by
    have := congrArg (fun w : w64 => uint.Z w) h1
    have e1 : uint.Z (W64 (s.length : Int)) = s.length := by word
    have e2 : uint.Z (W64 (t.length : Int)) = t.length := by word
    omega
  exact List.append_inj h2 hl

def sOk (s : SServer) : Prop := s.id.length < 2 ^ 63 ∧ s.addr.length < 2 ^ 63

theorem encServer_app {s t : SServer} {r r' : List w8} (hs : sOk s) (ht : sOk t)
    (h : encServer s ++ r = encServer t ++ r') : s = t ∧ r = r' := by
  unfold encServer at h
  simp only [List.append_assoc] at h
  obtain ⟨e1, h⟩ := encU64_app h
  obtain ⟨e2, h⟩ := encBytes_app hs.1 ht.1 h
  obtain ⟨e3, h⟩ := encBytes_app hs.2 ht.2 h
  refine ⟨?_, h⟩
  cases s; cases t; simp only at e1 e2 e3; rw [e1, e2, e3]

theorem encSrvs_app : ∀ (ss ts : List SServer) {r r' : List w8}, (∀ s ∈ ss, sOk s) → (∀ s ∈ ts, sOk s) →
    ss.length = ts.length → ss.flatMap encServer ++ r = ts.flatMap encServer ++ r' → ss = ts ∧ r = r'
  | [], [], _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | s :: ss, t :: ts, r, r', hs, ht, hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨e1, h⟩ := encServer_app (hs s (by simp)) (ht t (by simp)) h
    obtain ⟨e2, h⟩ := encSrvs_app ss ts (fun x hx => hs x (by simp [hx])) (fun x hx => ht x (by simp [hx]))
      (by simpa using hl) h
    exact ⟨by rw [e1, e2], h⟩

theorem encCfg_app {ss ts : List SServer} {r r' : List w8} (hs : ss.length < 2 ^ 63 ∧ ∀ s ∈ ss, sOk s)
    (ht : ts.length < 2 ^ 63 ∧ ∀ s ∈ ts, sOk s) (h : encCfg ss ++ r = encCfg ts ++ r') : ss = ts ∧ r = r' := by
  unfold encCfg at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := encU64_app h
  have hl : ss.length = ts.length := by
    have := congrArg (fun w : w64 => uint.Z w) h1
    have e1 : uint.Z (W64 (ss.length : Int)) = ss.length := by word
    have e2 : uint.Z (W64 (ts.length : Int)) = ts.length := by word
    omega
  exact encSrvs_app ss ts hs.2 ht.2 hl h

/-- **`encSnap` is injective on well-formed images.** -/
theorem encSnap_inj {S S' : SnapImg} (hS : S.Ok) (hS' : S'.Ok) (h : encSnap S = encSnap S') : S = S' := by
  obtain ⟨nid, lt⟩ := S
  obtain ⟨nid', lt'⟩ := S'
  unfold encSnap at h
  simp only at h
  obtain ⟨e0, h⟩ := encU64_app h
  subst e0
  unfold SnapImg.Ok at hS hS'
  simp only at hS hS'
  rcases lt with _ | ⟨m, b⟩ <;> rcases lt' with _ | ⟨m', b'⟩
  · rfl
  · simp only [List.append_assoc] at h
    have := (encU64_app (r := []) (by simpa using h)).1
    exact absurd this (by decide)
  · simp only [List.append_assoc] at h
    have := (encU64_app (r' := []) (by simpa using h)).1
    exact absurd this (by decide)
  · obtain ⟨hid, hsl, hb, hsv⟩ := hS
    obtain ⟨hid', hsl', hb', hsv'⟩ := hS'
    simp only at h
    simp only [List.append_assoc] at h
    obtain ⟨-, hn⟩ := encU64_app h
    obtain ⟨-, h0⟩ := encU64_app hn
    obtain ⟨e1, h1⟩ := encU64_app h0
    obtain ⟨e2, h2⟩ := encBytes_app hid hid' h1
    obtain ⟨e3, h3⟩ := encU64_app h2
    obtain ⟨e4, h4⟩ := encU64_app h3
    obtain ⟨e5, h5⟩ := encCfg_app ⟨hsl, hsv⟩ ⟨hsl', hsv'⟩ h4
    obtain ⟨e6, h6⟩ := encU64_app h5
    obtain ⟨e7, -⟩ := encBytes_app (r := []) (r' := []) hb hb' (by simpa using h6)
    obtain ⟨v, i, idx, t, svs, ci⟩ := m
    obtain ⟨v', i', idx', t', svs', ci'⟩ := m'
    simp only at e1 e2 e3 e4 e5 e6
    subst e1 e2 e3 e4 e5 e6 e7
    rfl


section aupd
variable {PROP : Type _} [BI PROP] [BIFUpdate PROP] {TA TB : Tele}

/-- Weakening an atomic update's commit postcondition with a wand (a copy of `readN0.lean`'s and gryff's `Lab/ClientSpec.lean`'s; not in
iris-lean at the pin, Rocq Iris's `atomic_update_wand`). -/
theorem rg_aupd_wand {Eo Ei : CoPset} {α : TA.Arg → PROP} {β Φ1 Φ2 : TA.Arg → TB.Arg → PROP} :
    atomic_update Eo Ei α β Φ1 ∗ (∀.. x, ∀.. y, Φ1 x y -∗ Φ2 x y) ⊢
      atomic_update Eo Ei α β Φ2 := by
  change _ ⊢ bi_greatest_fixpoint (atomic_update_pre Eo Ei α β Φ2) ()
  iintro ⟨HAU, HW⟩
  iapply greatest_fixpoint_coiter (atomic_update_pre Eo Ei α β Φ2)
    (fun _ => iprop(atomic_update Eo Ei α β Φ1 ∗ (∀.. x, ∀.. y, Φ1 x y -∗ Φ2 x y))) $$ [] [HAU HW]
  · iintro !> %_ ⟨H, HW⟩
    unfold atomic_update_pre
    ihave H := aupd_aacc $$ H
    iapply atomic_acc_wand $$ [HW] H
    isplit
    · iintro H
      dsimp only
      iframe H HW
    · iintro %x %y H1
      iapply HW $$ H1
  · iframe HAU HW

end aupd

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- `crashed`, at the generation's crash names. -/
abbrev rgCrashed : IProp GF := crashed (hC := hG.goose_localGS.goose_crashGS)

/-- **What the main goroutine has after `readN0`**, at its result `o` (`n0Of` of the marker): on a first start
the phase `unm` and its boot resources; on a restart `n`, the phase `rstd n g v` (the disk booted at the image
`I`, its record's half for `disk.Open`), the package's persistent part. -/
def rdPost (K : HCluster GF) (j : Nat) (rg : RG) : Option Nat → IProp GF
  | none => iprop(rgPh rg .unm ∗ dghostVar rg.γb (DFrac.own 1) (0 : Nat) ∗ token rg.γF ∗ token rg.γFs)
  | some n => iprop(∃ (g : DiskGen) (I : DiskImg) (v : Option GoString), rgPh rg (.rstd n g v) ∗
      ⌜N0Ok K.D.ns n ∧ g.γd = rg.dr ∧ g.f = fRaft rg.J ∧ g.R = rg.R ∧ I.Ok ∧ ∃ S : SnapImg, S.Ok ∧ v = some (encSnap S)⌝ ∗
      chosen K.γc n ∗ srvPkgP K n j ∗
      diskInv g (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) ∗
      ghostVar g.γw (1 : Qp).half ((I, W64 0, DiskWin.idle) : DiskRec))

/-- **`readN0`'s atomic update** (see the file header). -/
theorem rg_readN0_au (K : HCluster GF) (j : Nat) (rg : RG) (Ψ : Option Nat → IProp GF) :
    ⊢ rgInv K j rg -∗ rgPh rg .pre -∗ £ 2 -∗ dghostVar rg.γb (DFrac.own 1) (0 : Nat) -∗ token rg.γF -∗
      token rg.γFs -∗ (∀ o, (rdPost K j rg o ∨ rgCrashed) -∗ Ψ o) -∗
      AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) rg.dn0 s }> @ DurFs.durAuMask, ∅
        <{ DurFs.durSt (GF := GF) rg.dn0 s, COMM Ψ (n0Of K.D.ns s.cur) }> := by
  iintro #Hinv Hph ⟨Hlc1, Hlc2⟩ Hb HF HFs HK
  iauintro
  unfold atomic_acc
  iunfold rgInv at Hinv
  imod inv_acc (E := DurFs.durAuMask) rgN_sub_durAu $$ Hinv with ⟨Hi, Hclose⟩
  imod later_exists_except0 $$ Hi with ⟨%sn, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%ph, Hi⟩
  icases Hi with ⟨Hdn, Hph0, Hres⟩
  imod Hdn
  imod Hph0
  unfold rgPh
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑rgN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists sn
  iframe Hdn
  isplit
  · -- abort
    iintro Hdn
    imod Hclose2 with -
    imod Hclose $$ [Hdn Hph0 Hres] with -
    · inext; iexists sn, RPh.pre; iframe
    imodintro
    iframe
  -- the read
  iintro Hdn
  imod Hclose2 with -
  imod lc_fupd_elim_later $$ Hlc1 Hres with Hres
  unfold phRes
  icases Hres with ⟨%sr, %ss, Hdr, Hds, %Halt, Hcase⟩
  icases Hcase with ((⟨%Hu, HU⟩ | ⟨%n, %Hm, HM⟩) | Hcr)
  · -- no marker: `pre` → `unm`
    imod ghostVar_update_halves RPh.unm rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
    imod Hclose $$ [Hdn Hph0 Hdr Hds HU] with -
    · inext; iexists sn, RPh.unm
      iframe Hdn Hph0
      dsimp only
      iexists sr, ss
      iframe Hdr Hds
      isplitr; · ipureintro; exact Halt
      ileft; iframe HU; ipureintro; exact Hu
    imodintro
    rw [Hu.1]
    iapply HK
    ileft
    simp only [rdPost, rgPh]
    iframe
  · -- the marker of size `n`: the disk's boot at `dir/raft`'s image, `pre` → `rstd n g v`
    unfold rsrvM
    icases HM with ⟨%HN0, #Hc, #Hpp, %rc, %X, %svs, Hdc, %Hrc⟩
    obtain ⟨hsnapP, ⟨I, hI, hsr, hm, hci, hS⟩, hsn⟩ := Hrc
    obtain ⟨sr1, sr2⟩ := sr
    obtain ⟨ss1, ss2⟩ := ss
    simp only at Halt hsr hsn ⊢
    obtain ⟨rfl, rfl⟩ := Halt
    subst hsr
    imod (disk_boot rg.dr (fRaft rg.J) rg.R (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) I hI _) $$ Hdr
      with ⟨%g, %Hg, #Hdi, Htk, Hl, Hs, Hrec⟩
    imod ghostVar_update_halves (RPh.rstd n g ss1) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
    imod (dghostVar_update (1 : Nat) rg.γb (0 : Nat)) $$ Hb with Hb
    imod Hclose $$ [Hdn Hph0 Hds Hlc2 Hdc Hl Hs Hb HF HFs Htk] with -
    · inext; iexists sn, RPh.rstd n g ss1
      iframe Hdn Hph0
      dsimp only
      iframe Hds
      ileft
      iframe Hlc2 Hb HF HFs
      isplitr; · ipureintro; exact Hm
      isplitl [Htk]
      · unfold rgDisk; iframe Hdi Htk; ipureintro; exact Hg
      isplitr; · ipureintro; exact HN0
      iframe Hc Hpp
      iexists rc, X, svs, I.absL (W64 0), I.absS
      iframe Hdc Hl Hs
      ipureintro
      exact ⟨hsn, hsnapP, hm, hci, rfl, hS, I, hI, rfl⟩
    imodintro
    rw [Hm.1]
    iapply HK
    ileft
    simp only [rdPost, rgPh]
    iexists g, I, ss1
    iframe Hph Hc Hpp Hdi Hrec
    ipureintro
    obtain ⟨S, hS, hv, -⟩ := hsn
    exact ⟨HN0, Hg.1, Hg.2.1, Hg.2.2, hI, S, hS, hv⟩
  · -- crashed: the phase as it was
    iunfold rgCr at Hcr
    icases Hcr with ⟨#Hc, Htk⟩
    imod Hclose $$ [Hdn Hph0 Hdr Hds Htk] with -
    · inext; iexists sn, RPh.pre
      iframe Hdn Hph0
      dsimp only
      iexists sr, ss
      iframe Hdr Hds
      isplitr; · ipureintro; exact Halt
      iright; unfold rgCr; iframe Htk; iexact Hc
    imodintro
    iapply HK
    iright
    iexact Hc

/-- **`claim_pkg` with the generation's invariant open** (any mask holding the draw's). -/
theorem claim_pkg_E (K : HCluster GF) (n j : Nat) (hj : 1 ≤ j ∧ j ≤ K.D.ns) {E : CoPset} (hE : ↑drawN ⊆ E) :
    £ 1 ∗ drawInv K ∗ chosen K.γc n ∗ shareTok K j ⊢ |={E}=> srvPkg K n j := by
  iintro ⟨Hlc, #Hinv, #Hc, Htok⟩
  unfold drawInv
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with ⟨%m, Ha, Hcase⟩
  unfold chosen
  ihave %Hl := ghost_map_lookup $$ Ha Hc
  icases Hcase with (%Hm | ⟨%n', %Hm, Hd, #Hfi, Hlist⟩)
  · subst Hm
    exfalso
    simp at Hl
  subst Hm
  have hn : n' = n := by
    have := Hl
    rw [show ((∅ : GMap Nat Nat).insert 0 n').lookup 0 = some n' from lookup_insert _ _ _] at this
    exact Option.some.inj this
  subst hn
  ihave ⟨Hj, Hrest⟩ := (BigSepL.bigSepL_lookup_acc (range'_get K.D.ns j hj)).1 $$ Hlist
  icases Hj with (Hp | Ht)
  · imod Hclose $$ [Ha Hd Hrest Htok] with -
    · inext
      iexists _
      iframe Ha
      iright
      iexists n'
      iframe Hd Hfi
      isplitr; · ipureintro; rfl
      ihave H := Hrest $$ %j [Htok]
      · iright; iexact Htok
      rw [range'_set K.D.ns j hj]
      iexact H
    imodintro
    iexact Hp
  · unfold shareTok
    ihave %hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Ht Htok
    exfalso
    have := DFrac.valid_op_own hv.1
    simp at this

theorem drawN_sub_rgN : (↑drawN : CoPset) ⊆ ⊤ \ ↑rgN := by
  unfold drawN rgN; exact mask_ndot_ne' nroot "hraft.draw" "hraftrgen" (by decide)

/-- The persistent part of a package. -/
theorem srvPkg_P (K : HCluster GF) (n j : Nat) : srvPkg K n j ⊢ srvPkgP K n j ∗ srvPkg K n j := by
  iintro H
  unfold srvPkg
  icases H with ⟨#Hi, Hb, #Hf, #Hl⟩
  unfold srvBundle
  icases Hb with ⟨#Hs, H1, H2, H3, H4, H5, H6, #Hii⟩
  unfold srvPkgP sidJ
  iframe Hi Hf Hl Hs Hii
  iframe

/-- **What the main goroutine has after the first start's boot step** (`unm` → `fresh n g gs`): the stores'
invariants, their records' halves for `Fresh`/`FreshSnaps`, the empty stores' views. -/
def freshPost (K : HCluster GF) (j : Nat) (rg : RG) (n : Nat) : IProp GF :=
  iprop(∃ (g : DiskGen) (gs : SnapGen), rgPh rg (.fresh n g gs) ∗
    ⌜g.γd = rg.dr ∧ g.f = fRaft rg.J ∧ g.R = rg.R ∧ gs.γd = rg.ds ∧ gs.f = fSnap rg.J ∧ gs.R = rg.R⌝ ∗
    srvPkgP K n j ∗ diskInv g (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) ∗
    ghostVar g.γw (1 : Qp).half ((emptyImg, W64 0, DiskWin.fresh false) : DiskRec) ∗
    diskOwnL g LogAbs.empty ∗ diskOwnS g ⟨∅, ∅⟩ ∗ snapsInv gs (rgQc K j n rg) (token rg.γFs) ∗
    ghostVar gs.γw (1 : Qp).half ((none, none, SnapWin.fresh false) : SnapRec) ∗ snapsOwn gs none)

/-- **The first start's boot step** (`unm` → `fresh n g gs`): the package claimed (or found claimed), the
stores booted empty over the generation's families. -/
theorem rg_unm_fresh (K : HCluster GF) (j : Nat) (rg : RG) (n : Nat) (hj : 1 ≤ j ∧ j ≤ K.D.ns) (hn : N0Ok K.D.ns n) :
    ⊢ rgInv K j rg -∗ rgPh rg .unm -∗ £ 1 -∗ £ 1 -∗ £ 2 -∗ drawInv K -∗ chosen K.γc n -∗ token rg.γF -∗ token rg.γFs -∗
      |NC={⊤}=> freshPost K j rg n := by
  iintro #Hinv Hph Hlc1 Hlc2 Hlc3 #Hdraw #Hc HF HFs Hnc
  iunfold rgInv at Hinv
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc1 Hi with ⟨%sn, %ph, Hdn, Hph0, Hres⟩
  unfold rgPh
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  unfold phRes
  icases Hres with ⟨%sr, %ss, Hdr, Hds, %Halt, (⟨%Hu, HU⟩ | Hcr)⟩
  rotate_left
  · iunfold rgCr at Hcr
    icases Hcr with ⟨Hcr, -⟩
    iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr
  -- the package, claimed now or by an earlier generation of this first start
  ihave Hpkg : iprop(|={⊤ \ ↑rgN}=> srvPkg K n j) $$ [HU Hlc2]
  · unfold rsrvU
    icases HU with (Htok | ⟨%n', %-, #Hc', Hp⟩)
    · iapply claim_pkg_E K n j hj drawN_sub_rgN $$ [Hlc2 Htok]
      iframe Hlc2 Htok Hdraw Hc
    · ihave %He := chosen_agree K.γc n n' $$ [Hc Hc']
      · iframe Hc Hc'
      subst n'
      imodintro; iexact Hp
  imod Hpkg with Hpkg
  ihave ⟨#Hpp, Hpkg⟩ := srvPkg_P K n j $$ Hpkg
  imod (disk_boot_fresh rg.dr (fRaft rg.J) rg.R (rgWl K j n rg) (rgWs K j n rg) (token rg.γF) sr _) $$ Hdr HF
    with ⟨%g, %Hg, #Hdi, Htk, Hl, Hs, Hrec⟩
  imod (snap_boot_fresh rg.ds (fSnap rg.J) rg.R (rgQc K j n rg) (token rg.γFs) ss _) $$ Hds HFs
    with ⟨%gs, %Hgs, #Hsi, Htks, Hso, Hrecs⟩
  imod ghostVar_update_halves (RPh.fresh n g gs) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
  imod Hclose $$ [Hdn Hph0 Hpkg Htk Htks Hlc3] with -
  · inext; iexists sn, RPh.fresh n g gs
    iframe Hdn Hph0
    dsimp only
    ileft
    iframe Hpkg Hc Hlc3
    isplitr; · ipureintro; exact ⟨Hu, hn⟩
    isplitl [Htk]
    · unfold rgDisk; iframe Hdi Htk; ipureintro; exact Hg
    · unfold rgSnaps; iframe Hsi Htks; ipureintro; exact Hgs
  imodintro
  iframe Hnc
  unfold freshPost rgPh
  iexists g, gs
  iframe Hph Hpp Hdi Hrec Hl Hs Hsi Hrecs Hso
  ipureintro
  exact ⟨Hg.1, Hg.2.1, Hg.2.2, Hgs.1, Hgs.2.1, Hgs.2.2⟩

/-- **The marker's write** (`durable.Write(n0File(dir), [n])`'s two atomic updates): the rename moves `fresh` to
`mark` (the bootstrapped stores' views, the boot phase `1` and the stores' `Wf` tokens deposited), the sync moves
`mark` to `marked`. -/
theorem rg_mark_au (K : HCluster GF) (j : Nat) (rg : RG) (n : Nat) (g : DiskGen) (gs : SnapGen) (sst : StableAbs)
    (hsst : bootSst K n j sst) (hn6 : 1 ≤ n ∧ n ≤ K.D.ns) (Ψ : IProp GF) :
    ⊢ rgInv K j rg -∗ rgPh rg (.fresh n g gs) -∗ £ 2 -∗
      diskOwnL g (freshDur (K.γs n).cv (K.γs n).g (sidJ j) sst).A -∗ diskOwnS g sst -∗ snapsOwn gs none -∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) -∗ token rg.γF -∗ token rg.γFs -∗ (rgPh rg (.marked n g gs) -∗ Ψ) -∗
      AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) rg.dn0 s }> @ DurFs.durAuMask, ∅
        <{ DurFs.durSt (GF := GF) rg.dn0 ⟨some [W8 n], some s.cur⟩, COMM DurFs.durWriteSync (GF := GF) rg.dn0 Ψ }> := by
  have hn0 : n0Of K.D.ns (some [W8 n]) = some n := by
    unfold n0Of
    have hns : K.D.ns ≤ 255 := K.hD.ns_le
    have : uint.nat (W8 (n : Int)) = n := by word
    simp only [this]
    rw [if_pos hn6]
  iintro #Hinv Hph ⟨Hlc1, Hlc2⟩ Hl Hs Hso Hb HF HFs HK
  iauintro
  unfold atomic_acc
  iunfold rgInv at Hinv
  imod inv_acc (E := DurFs.durAuMask) rgN_sub_durAu $$ Hinv with ⟨Hi, Hclose⟩
  imod later_exists_except0 $$ Hi with ⟨%sn, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%ph, Hi⟩
  icases Hi with ⟨Hdn, Hph0, Hres⟩
  imod Hdn
  imod Hph0
  unfold rgPh
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑rgN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists sn
  iframe Hdn
  isplit
  · -- abort
    iintro Hdn
    imod Hclose2 with -
    imod Hclose $$ [Hdn Hph0 Hres] with -
    · inext; iexists sn, RPh.fresh n g gs; iframe
    imodintro
    iframe
  -- the rename
  iintro Hdn
  imod Hclose2 with -
  imod lc_fupd_elim_later $$ Hlc1 Hres with Hres
  dsimp only [phRes]
  icases Hres with (⟨%Hf, Hrest⟩ | Hcr)
  · imod ghostVar_update_halves (RPh.mark n g gs) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
    imod Hclose $$ [Hdn Hph0 Hrest Hl Hs Hso Hb HF HFs] with -
    · inext; iexists ⟨some [W8 n], some sn.cur⟩, RPh.mark n g gs
      iframe Hdn Hph0
      dsimp only
      ileft
      icases Hrest with ⟨#Hc, Hpkg, Hd, Hsn, Hlc⟩
      iframe Hc Hpkg Hd Hsn Hlc Hso Hb HF HFs
      isplitr
      · ipureintro
        refine ⟨⟨hn0, ?_⟩, Hf.2⟩
        intro v hv
        simp only [Option.some.injEq] at hv
        subst hv
        exact Hf.1.1
      iexists sst
      iframe Hl Hs
      ipureintro; exact hsst
    imodintro
    -- the sync
    iintro Hnc
    iauintro
    unfold atomic_acc
    imod inv_acc (E := DurFs.durAuMask) rgN_sub_durAu $$ Hinv with ⟨Hi, Hclose⟩
    imod later_exists_except0 $$ Hi with ⟨%sn1, Hi⟩
    imod later_exists_except0 $$ Hi with ⟨%ph1, Hi⟩
    icases Hi with ⟨Hdn, Hph0, Hres⟩
    imod Hdn
    imod Hph0
    ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
    subst Hag
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑rgN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iexists sn1
    iframe Hdn
    isplit
    · iintro Hdn
      imod Hclose2 with -
      imod Hclose $$ [Hdn Hph0 Hres] with -
      · inext; iexists sn1, RPh.mark n g gs; iframe
      imodintro
      iframe
    iintro Hdn
    imod Hclose2 with -
    imod lc_fupd_elim_later $$ Hlc2 Hres with Hres
    dsimp only [phRes]
    icases Hres with (⟨%Hm, Hrest⟩ | Hcr)
    · imod ghostVar_update_halves (RPh.marked n g gs) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
      imod Hclose $$ [Hdn Hph0 Hrest] with -
      · inext; iexists ⟨sn1.cur, none⟩, RPh.marked n g gs
        iframe Hdn Hph0
        dsimp only
        ileft
        iframe Hrest
        ipureintro
        exact ⟨⟨Hm.1.1, rfl⟩, Hm.2⟩
      imodintro
      iframe Hnc
      iapply HK
      iexact Hph
    · iunfold rgCr at Hcr
      icases Hcr with ⟨Hcr, -⟩
      iexfalso
      iapply notCrashed_crashed $$ Hnc Hcr
  · -- crashed: the phase as it was; the sync refutes it
    iunfold rgCr at Hcr
    icases Hcr with ⟨#Hcr, Htk⟩
    imod Hclose $$ [Hdn Hph0 Htk] with -
    · inext; iexists ⟨some [W8 n], some sn.cur⟩, RPh.fresh n g gs
      iframe Hdn Hph0
      dsimp only
      iright; unfold rgCr; iframe Htk; iexact Hcr
    imodintro
    iintro Hnc
    iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr

/-- **What raft is armed with** (`raft_arm_at`'s results the main goroutine keeps for `NewRaft`), at the
generation's raft context `rc` and crash state `X`. -/
def armPost (rc : RCtx GF) (X : SrvDur) : IProp GF :=
  iprop(srvVP rc X.s X.tp X.dp ∗ stVS rc X.D X.A.staged ∗ termV rc X.s.term ∗ cidxV rc X.s.cidx ∗
    monoNatAuthOwn rc.dur.applied (1 : Qp).half 0 ∗
    (monoNatAuthOwn rc.dur.applied (1 : Qp).half 0 ∨ ⌜∃ d, X.dp = some d⌝) ∗
    monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗
    ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
    (ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half stFollower ∗ ghostVar rc.dur.role (1 : Qp).half.half stFollower ∗ monoNatAuthOwn rc.dur.ci 1 0 ∗ monoNatAuthOwn rc.dur.reg 1 0) ∗
    dghostVar rc.dur.boot (DFrac.own (1 : Qp).half) (some (X.A, X.lat)))

theorem rgN_gprotN : (↑gprotN : CoPset) ⊆ ⊤ \ ↑rgN := by
  unfold gprotN rgN; exact mask_ndot_ne' nroot "gprot" "hraftrgen" (by decide)

/-- **The first start's arm step** (`marked` → `armed`): the genesis bundle and the bootstrapped stores' views
make the vacant server (`fresh_vacant`), armed at the generation's names (`raft_arm_at`); raft's crash invariant
and token go to `rgInv`, the boot phase to `2` (`armedP`). -/
theorem rg_arm_fresh [ReceiptBoundLe GF (2 ^ 62)] (K : HCluster GF) (j : Nat) (rg : RG) (n : Nat) (g : DiskGen) (gs : SnapGen) (alb : GName) :
    ⊢ rgInv K j rg -∗ rgPh rg (.marked n g gs) -∗ £ 1 -∗ £ 1 -∗ durNamesOwn rg.dn -∗
      |NC={⊤}=> ∃ sst : StableAbs, ⌜bootSst K n j sst⌝ ∗ rgPh rg (.armed n g gs alb) ∗ armedP rg ∗
        srvDurInvRaw (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) ∗
        armPost (rcOf K n g gs alb rg.dn) (freshDur (K.γs n).cv (K.γs n).g (sidJ j) sst) := by
  iintro #Hinv Hph Hlc1 Hlc2 Hdn Hnc
  iunfold rgInv at Hinv
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc1 Hi with ⟨%sn, %ph, Hdn0, Hph0, Hres⟩
  unfold rgPh
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  dsimp only [phRes]
  icases Hres with (⟨%Hm, #Hc, Hpkg, Hd, Hsn, Hlc, ⟨%sst, %Hsst, Hl, Hs⟩, Hso, Hb, HF, HFs⟩ | Hcr)
  rotate_left
  · iunfold rgCr at Hcr
    icases Hcr with ⟨Hcr, -⟩
    iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr
  ihave ⟨#Hpp, Hpkg⟩ := srvPkg_P K n j $$ Hpkg
  unfold srvPkg
  icases Hpkg with ⟨-, Hbun, -, -⟩
  ihave ⟨#Hsrv, Hvac⟩ := fresh_vacant (K.γs n) (sidJ j) (rcOf K n g gs alb rg.dn) sst Hsst $$ [Hbun Hl Hs Hso]
  · simp only [rcOf]; iframe Hbun Hl Hs Hso
  -- (#68 H2b, hook R9) the kit's quarter of the image, from its invariant, for the arm's resync
  ihave #Hpp2 := Hpp
  iunfold srvPkgP at Hpp2
  icases Hpp2 with ⟨#HI2, -, -, -, #Hii⟩
  ihave #HIF := imgFree_inv (K.γs n) (sidJ j) $$ Hii
  imod (imgFree_open (K.γs n) (nroot .@ "hraftimg") (sidJ j) (⊤ \ ↑rgN) (by unfold rgN; solve_ndisj)) $$ HIF
    with ⟨%mc, Hq2, Hicl⟩
  imod (raft_arm_at (K.γs n) (sidJ j) (E := (⊤ \ ↑rgN) \ ↑(nroot .@ "hraftimg")) (by unfold gprotN rgN; solve_ndisj)
      (rcOf K n g gs alb rg.dn) rg.dn _ _) $$ [Hvac Hdn Hq2]
    with ⟨#Hdi, Htok, Hsvp, Hstvs, Htv, Hcv, Hap1, Hap2, Hcomp, Hpend, Hpw, Hboot, ⟨%mc', Hq2⟩⟩
  · iframe Hvac Hdn Hq2; iframe #
  imod Hicl $$ %mc' Hq2 with -
  rw [show ({ rcOf K n g gs alb rg.dn with dur := rg.dn } : RCtx GF) = rcOf K n g gs alb rg.dn from rfl]
  imod (dghostVar_update (2 : Nat) rg.γb (1 : Nat)) $$ Hb with Hb
  imod (dghostVar_persist rg.γb 1 (2 : Nat)) $$ Hb with #Ha
  imod ghostVar_update_halves (RPh.armed n g gs alb) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
  imod Hclose $$ [Hdn0 Hph0 Hd Hsn Hlc Hlc2 Hdi Htok HF HFs] with -
  · inext; iexists sn, RPh.armed n g gs alb
    iframe Hdn0 Hph0
    dsimp only
    ileft
    iframe Hd Hsn Hc Hpp HF HFs
    isplitr; · ipureintro; exact Hm
    isplitl [Hlc Hlc2]
    · icombine Hlc Hlc2 as Hlc; iexact Hlc
    iframe Hdi Htok
    unfold armedP; iexact Ha
  imodintro
  iframe Hnc
  iexists sst
  unfold armedP armPost
  iframe Hph Ha Hdi Hsvp Hstvs Htv Hcv
  simp only [rcOf]
  iframe Hap1 Hap2 Hcomp Hpend Hpw Hboot
  ipureintro; exact Hsst

/-- Two images' latests matching one decoded latest are the same up to the servers slice. -/
theorem latEquiv_of_match (lat lat' : SnapLatest) (L : SLat)
    (svs svs' : List github_com.hashicorp.raft.Server)
    (h1 : latMatch lat L svs) (h2 : latMatch lat' L svs') :
    latSrvs (GF := GF) lat' svs' ⊢ latEquiv lat lat' svs := by
  rcases lat with _ | ⟨m, b⟩ <;> rcases lat' with _ | ⟨m', b'⟩ <;> rcases L with _ | ⟨sm, bl⟩ <;>
    simp only [latMatch] at h1 h2
  · iintro -; dsimp only [latEquiv]; itrivial
  · obtain ⟨hb1, hm1, hs1⟩ := h1
    obtain ⟨hb2, hm2, hs2⟩ := h2
    have hsv : svs' = svs := map_srvOf_inj _ _ (by rw [← hs1, ← hs2])
    subst hsv hb1
    dsimp only [latSrvs, latEquiv]
    iintro #H
    iframe H
    ipureintro
    unfold metaPure at hm1 hm2
    unfold metaEquiv
    simp_all

/-- **`OpenSnaps`' two atomic updates** on the generation's invariant (`rstd n g v` → `rst n g gs`): the read
commits nothing; the boot hands `dir/snap`'s `durSt` to the snapshot store and moves the phase to `rst`, the dead
state's latest re-read through the store's new view (`latEquiv`, the image being the one `rstd` recorded:
`encSnap_inj`). On the crashed side the phase moves with its `rgCr` and the continuation gets `crashed`. -/
theorem rg_opensnaps_au (K : HCluster GF) (j : Nat) (rg : RG) (n : Nat) (g : DiskGen) (v : Option GoString)
    (hv : ∃ S : SnapImg, S.Ok ∧ v = some (encSnap S)) (Ψ : SnapGen → Loc → IProp GF) :
    ⊢ rgInv K j rg -∗ rgPh rg (.rstd n g v) -∗ £ 2 -∗
      (∀ (gs : SnapGen) (s : Loc),
        ((rgPh rg (.rst n g gs) ∗ ⌜gs.γd = rg.ds ∧ gs.f = fSnap rg.J ∧ gs.R = rg.R⌝) ∨ rgCrashed) -∗
        isSnaps gs s (rgQc K j n rg) (token rg.γFs) -∗ Ψ gs s) -∗
      AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) rg.ds s ∗
          ⌜s = ⟨v, none⟩ ∧ ∃ S : SnapImg, S.Ok ∧ v = some (encSnap S)⌝ }> @ DurFs.durAuMask, ∅
        <{ DurFs.durSt (GF := GF) rg.ds s, COMM
          AU <{ ∃∃ s : DurFs.DurSt, DurFs.durSt (GF := GF) rg.ds s ∗ ⌜s = ⟨v, none⟩⌝ }> @ ⊤, ∅
            <{ ∀∀ (gs : SnapGen) (lat' : SnapLatest), ⌜gs.γd = rg.ds ∧ gs.f = fSnap rg.J ∧ gs.R = rg.R⌝ ∗
                snapsInv gs (rgQc K j n rg) (token rg.γFs) ∗ token gs.γk ∗ snapsOwn gs lat' ∗
                ∃ (S : SnapImg) (svs' : List github_com.hashicorp.raft.Server),
                  ⌜S.Ok ∧ v = some (encSnap S) ∧ latMatch lat' S.latest svs'⌝ ∗ latSrvs lat' svs',
              COMM (∀ s : Loc, isSnaps gs s (rgQc K j n rg) (token rg.γFs) -∗ Ψ gs s) }> }> := by
  iintro #Hinv Hph ⟨Hlc1, Hlc2⟩ HK
  iauintro
  unfold atomic_acc
  iunfold rgInv at Hinv
  imod inv_acc (E := DurFs.durAuMask) rgN_sub_durAu $$ Hinv with ⟨Hi, Hclose⟩
  imod later_exists_except0 $$ Hi with ⟨%sn, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%ph, Hi⟩
  icases Hi with ⟨Hdn, Hph0, Hres⟩
  imod Hph0
  unfold rgPh
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  dsimp only [phRes]
  icases Hres with ⟨Hds, Hres⟩
  imod Hds
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ DurFs.durAuMask \ ↑rgN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists ⟨v, none⟩
  iframe Hds
  isplitr; · ipureintro; exact ⟨rfl, hv⟩
  isplit
  · -- abort
    iintro ⟨Hds, -⟩
    imod Hclose2 with -
    imod Hclose $$ [Hdn Hph0 Hds Hres] with -
    · inext; iexists sn, RPh.rstd n g v; iframe Hdn Hph0; dsimp only [phRes]; iframe
    imodintro
    iframe
  -- the read: nothing changes
  iintro Hds
  imod Hclose2 with -
  imod Hclose $$ [Hdn Hph0 Hds Hres] with -
  · inext; iexists sn, RPh.rstd n g v; iframe Hdn Hph0; dsimp only [phRes]; iframe
  imodintro
  -- the boot
  iauintro
  unfold atomic_acc
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  imod later_exists_except0 $$ Hi with ⟨%sn, Hi⟩
  imod later_exists_except0 $$ Hi with ⟨%ph, Hi⟩
  icases Hi with ⟨Hdn, Hph0, Hres⟩
  imod Hph0
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  dsimp only [phRes]
  icases Hres with ⟨Hds, Hres⟩
  imod Hds
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑rgN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists ⟨v, none⟩
  iframe Hds
  isplitr; · ipureintro; rfl
  isplit
  · -- abort
    iintro ⟨Hds, -⟩
    imod Hclose2 with -
    imod Hclose $$ [Hdn Hph0 Hds Hres] with -
    · inext; iexists sn, RPh.rstd n g v; iframe Hdn Hph0; dsimp only [phRes]; iframe
    imodintro
    iframe
  iintro %gs %lat' ⟨%Hgs, #Hsi, Htks, Hso, %S, %svs', %HS, #Hls'⟩
  imod Hclose2 with -
  imod lc_fupd_elim_later $$ Hlc1 Hres with Hres
  icases Hres with (⟨%Hm, Hd, Hlc, %HN0, #Hc, #Hpp, ⟨%rc, %X, %svs, %A, %S0, Hdc, Hl, Hs, %Hp⟩, Hb, HF, HFs⟩ | Hcr)
  · obtain ⟨⟨S1, hS1, hv1, hm1⟩, hrest⟩ := Hp
    obtain ⟨hS, hvS, hmS⟩ := HS
    have hSS : S1 = S := encSnap_inj hS1 hS (by rw [hv1] at hvS; exact Option.some.inj hvS)
    subst hSS
    ihave #He := latEquiv_of_match X.lat lat' S1.latest svs svs' hm1 hmS $$ Hls'
    imod ghostVar_update_halves (RPh.rst n g gs) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
    imod Hclose $$ [Hdn Hph0 Hd Hlc Hlc2 Hdc Hl Hs Hso Hb HF HFs Htks] with -
    · inext; iexists sn, RPh.rst n g gs
      iframe Hdn Hph0
      dsimp only [phRes]
      ileft
      iframe Hd Hc Hpp Hb HF HFs
      isplitr; · ipureintro; exact Hm
      isplitl [Htks]
      · unfold rgSnaps; iframe Hsi Htks; ipureintro; exact Hgs
      isplitl [Hlc Hlc2]
      · icombine Hlc Hlc2 as Hlc; iexact Hlc
      isplitr; · ipureintro; exact HN0
      iexists rc, X, svs, A, S0, lat'
      iframe Hdc Hl Hs Hso He
      ipureintro; exact hrest
    imodintro
    iintro %s Hsn
    iapply HK $$ %gs %s [Hph] Hsn
    ileft; iframe Hph; ipureintro; exact Hgs
  · -- crashed: the phase moves with its crashed side
    iunfold rgCr at Hcr
    icases Hcr with ⟨#Hcr, Htk⟩
    imod ghostVar_update_halves (RPh.rst n g gs) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
    imod Hclose $$ [Hdn Hph0 Htk] with -
    · inext; iexists sn, RPh.rst n g gs
      iframe Hdn Hph0
      dsimp only [phRes]
      iright; unfold rgCr; iframe Htk; iexact Hcr
    imodintro
    iintro %s Hsn
    iapply HK $$ %gs %s [] Hsn
    iright; iexact Hcr

/-- **The restart's arm step** (`rst` → `armed`): the dead state and the stores' views make the vacant server
(`rst_vacant`), armed at the generation's names (`raft_arm_at`); raft's crash invariant and token go to `rgInv`,
the boot phase to `2` (`armedP`). -/
theorem rg_arm_rst [ReceiptBoundLe GF (2 ^ 62)] (K : HCluster GF) (j : Nat) (rg : RG) (n : Nat) (g : DiskGen)
    (gs : SnapGen) (alb : GName) :
    ⊢ rgInv K j rg -∗ rgPh rg (.rst n g gs) -∗ £ 1 -∗ £ 1 -∗ durNamesOwn rg.dn -∗
      |NC={⊤}=> ∃ X : SrvDur, ⌜RecOk X⌝ ∗ rgPh rg (.armed n g gs alb) ∗ armedP rg ∗
        srvDurInvRaw (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) ∗ armPost (rcOf K n g gs alb rg.dn) X := by
  iintro #Hinv Hph Hlc1 Hlc2 Hdn Hnc
  iunfold rgInv at Hinv
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc1 Hi with ⟨%sn, %ph, Hdn0, Hph0, Hres⟩
  unfold rgPh
  ihave %Hag := ghostVar_agree _ _ _ _ _ $$ Hph Hph0
  subst Hag
  dsimp only [phRes]
  icases Hres with (⟨%Hm, Hd, Hsn, Hlc, %HN0, #Hc, #Hpp, ⟨%rc, %X, %svs, %A, %S, %lat', Hdc, Hl, Hs, Hso, #He,
    %Hp⟩, Hb, HF, HFs⟩ | Hcr)
  rotate_left
  · iunfold rgCr at Hcr
    icases Hcr with ⟨Hcr, -⟩
    iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr
  ihave ⟨%Hct, Hdc⟩ := deadCoreH_hcont (K.γs n) (sidJ j) rc X svs $$ Hdc
  ihave #HI : iprop(Inv (K.γs n)) $$ [Hpp]
  · unfold srvPkgP; icases Hpp with ⟨#HI, -⟩; iexact HI
  obtain ⟨hsnapP, hrest⟩ := Hp
  ihave #Hpp3 := Hpp
  iunfold srvPkgP at Hpp3
  icases Hpp3 with ⟨-, -, -, -, #Hii0⟩
  ihave #HIF0 := imgFree_inv (K.γs n) (sidJ j) $$ Hii0
  imod (rst_vacant (K.γs n) (sidJ j) rgN_gprotN (nroot .@ "hraftimg")
      ⟨by unfold rgN; solve_ndisj, by unfold gprotN rgN; solve_ndisj⟩ rc (rcOf K n g gs alb rg.dn) X A S lat' svs
      ⟨hsnapP.symm, hrest⟩ Hct) $$ [HI HIF0 Hdc Hl Hs Hso He] with ⟨%X', Hvac, %Hrec⟩
  · simp only [rcOf]; iframe HI HIF0 Hdc Hl Hs Hso He
  -- (#68 H2b, hook R9) the kit's quarter of the image, from its invariant, for the arm's resync
  ihave #Hpp2 := Hpp
  iunfold srvPkgP at Hpp2
  icases Hpp2 with ⟨#HI2, -, -, -, #Hii⟩
  ihave #HIF := imgFree_inv (K.γs n) (sidJ j) $$ Hii
  imod (imgFree_open (K.γs n) (nroot .@ "hraftimg") (sidJ j) (⊤ \ ↑rgN) (by unfold rgN; solve_ndisj)) $$ HIF
    with ⟨%mc, Hq2, Hicl⟩
  imod (raft_arm_at (K.γs n) (sidJ j) (E := (⊤ \ ↑rgN) \ ↑(nroot .@ "hraftimg")) (by unfold gprotN rgN; solve_ndisj)
      (rcOf K n g gs alb rg.dn) rg.dn _ _) $$ [Hvac Hdn Hq2]
    with ⟨#Hdi, Htok, Hsvp, Hstvs, Htv, Hcv, Hap1, Hap2, Hcomp, Hpend, Hpw, Hboot, ⟨%mc', Hq2⟩⟩
  · iframe Hvac Hdn Hq2; iframe #
  imod Hicl $$ %mc' Hq2 with -
  rw [show ({ rcOf K n g gs alb rg.dn with dur := rg.dn } : RCtx GF) = rcOf K n g gs alb rg.dn from rfl]
  imod (dghostVar_update (2 : Nat) rg.γb (1 : Nat)) $$ Hb with Hb
  imod (dghostVar_persist rg.γb 1 (2 : Nat)) $$ Hb with #Ha
  imod ghostVar_update_halves (RPh.armed n g gs alb) rg.γph _ _ $$ Hph Hph0 with ⟨Hph, Hph0⟩
  imod Hclose $$ [Hdn0 Hph0 Hd Hsn Hlc Hlc2 Hdi Htok HF HFs] with -
  · inext; iexists sn, RPh.armed n g gs alb
    iframe Hdn0 Hph0
    dsimp only
    ileft
    iframe Hd Hsn Hc Hpp HF HFs
    isplitr; · ipureintro; exact ⟨Hm, HN0⟩
    isplitl [Hlc Hlc2]
    · icombine Hlc Hlc2 as Hlc; iexact Hlc
    iframe Hdi Htok
    unfold armedP; iexact Ha
  imodintro
  iframe Hnc
  iexists X'
  unfold armedP armPost
  iframe Hph Ha Hdi Hsvp Hstvs Htv Hcv
  simp only [rcOf]
  iframe Hap1 Hap2 Hcomp Hpend Hpw Hboot
  ipureintro; exact Hrec

/-! ### The bootstrap's lend -/

/-- The boot phase `0` is the main goroutine's half and the two lends. -/
theorem bootLend_split (rg : RG) :
    dghostVar (GF := GF) rg.γb (DFrac.own 1) (0 : Nat) ⊢
      dghostVar rg.γb (DFrac.own (1 : Qp).half) (0 : Nat) ∗ bootLend rg ∗ bootLend rg := by
  have hs : ∀ q : Qp, dghostVar (GF := GF) rg.γb (DFrac.own q) (0 : Nat) ⊢
      dghostVar rg.γb (DFrac.own q.half) (0 : Nat) ∗ dghostVar rg.γb (DFrac.own q.half) (0 : Nat) := by
    intro q
    iintro H
    iapply dghostVar_split
    rw [DFrac.op_own, Qp.half_add_half]
    iexact H
  iintro H
  unfold bootLend
  icases hs 1 $$ H with ⟨H1, H2⟩
  icases hs (1 : Qp).half $$ H2 with ⟨H2, H3⟩
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  iexact H3

/-- ... and back. -/
theorem bootLend_join (rg : RG) :
    dghostVar (GF := GF) rg.γb (DFrac.own (1 : Qp).half) (0 : Nat) ∗ bootLend rg ∗ bootLend rg ⊢
      dghostVar rg.γb (DFrac.own 1) (0 : Nat) := by
  iintro ⟨H1, H2, H3⟩
  unfold bootLend dghostVar at *
  rw [show (DFrac.own 1 : DFrac) = DFrac.own (1 : Qp).half • (DFrac.own (1 : Qp).half.half •
      DFrac.own (1 : Qp).half.half) by rw [DFrac.op_own, DFrac.op_own, Qp.half_add_half, Qp.half_add_half],
    DFracAgree.mk_op, DFracAgree.mk_op]
  iapply (own_op _ _ _).2
  iframe H1
  iapply (own_op _ _ _).2
  iframe

/-- A log window lent back: the kept half refutes raft's side. -/
theorem rgWl_lend (K : HCluster GF) (j n : Nat) (rg : RG) (op : LogOp) :
    dghostVar (GF := GF) rg.γb (DFrac.own (1 : Qp).half) (0 : Nat) ∗ rgWl K j n rg op ⊢
      dghostVar rg.γb (DFrac.own (1 : Qp).half) (0 : Nat) ∗ bootLend rg := by
  iintro ⟨Hb, Hw⟩
  unfold rgWl
  icases Hw with (⟨Ha, -⟩ | Hl)
  · unfold armedP
    ihave %H := dghostVar_agree _ _ _ _ _ $$ Hb Ha
    exact absurd H (by decide)
  · iframe

/-- A stable window lent back. -/
theorem rgWs_lend (K : HCluster GF) (j n : Nat) (rg : RG) (op : StableOp) :
    dghostVar (GF := GF) rg.γb (DFrac.own (1 : Qp).half) (0 : Nat) ∗ rgWs K j n rg op ⊢
      dghostVar rg.γb (DFrac.own (1 : Qp).half) (0 : Nat) ∗ bootLend rg := by
  iintro ⟨Hb, Hw⟩
  unfold rgWs
  icases Hw with (⟨Ha, -⟩ | Hl)
  · unfold armedP
    ihave %H := dghostVar_agree _ _ _ _ _ $$ Hb Ha
    exact absurd H (by decide)
  · iframe

end lemmas

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
