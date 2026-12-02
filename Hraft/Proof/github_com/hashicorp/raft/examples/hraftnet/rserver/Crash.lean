/-
(hraft_robust R6) **The crash wand's lemmas on raft's dead crash state** (`rg_crash`'s pieces):
* `bundle_deadCore`: the genesis state's dead crash state (a first start's crash after the bootstrap: `mark`);
* `dead_compact`: a compaction (`logWin`'s second disjunct, `DeleteRange(mn, mx)` with the frontier, latest and
  durable bounds of `mx`) that survived keeps the dead crash state valid over the image with the prefix deleted
  (`lo` raised to `mx + 1`), with `raft_crash_auth`'s authorities.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Vacant
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.Crash
public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SnapCrash
public import Hraft.Proof.github_com.hashicorp.raft.core.SnapFire

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.disk
open EtcdGrove

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

variable (γ : GNames) (i : SID)

/-- **The genesis state's dead crash state** (see the file header), at any context. -/
theorem bundle_deadCore (rc : RCtx GF) (sst : StableAbs)
    (hsst : sst.ints.lookup (go!"CurrentTerm" : List w8) = (if i ∈ γ.cv γ.g.data then some (W64 1) else none) ∧
      sst.ints.lookup (go!"LastVoteTerm" : List w8) = none) :
    srvBundle γ i ⊢ isSrv γ i ∗ inv (nroot .@ "hraftimg") iprop(∃ m : Img, imgQ γ i m) ∗
      deadCore γ rc i (freshDur γ.cv γ.g i sst) := by
  iintro Hb
  ihave #Hii : inv (nroot .@ "hraftimg") iprop(∃ m : Img, imgQ γ i m) $$ [Hb]
  · unfold srvBundle; icases Hb with ⟨-, -, -, -, -, -, -, #Hii⟩; iexact Hii
  ihave ⟨#Hs, Hv⟩ := fresh_vacant γ i
    { rc with ownL := fun _ => iprop(True), ownS := fun _ => iprop(True), ownSS := fun _ => iprop(True) } sst hsst
    $$ [Hb]
  · iframe Hb
    isplitl []; · itrivial
    isplitl []; · itrivial
    itrivial
  iframe Hs Hii
  iunfold srvVacant at Hv
  icases Hv with ⟨Ho, Hdv, Hlc, Htc, Hcc, -, -, -, %Hp, -, Htp, Hdp, Him⟩
  obtain ⟨hlo, hlc, hvm, htd, hci, -, -, hrest⟩ := Hp
  unfold deadCore
  iframe Ho Hdv Hlc Htc Hcc Htp Hdp Him
  isplitl []
  · ipureintro; exact ⟨hlo, hlc, hvm, htd, hci, hrest⟩
  unfold latestDur latestOk freshDur
  dsimp only
  isplitl []; · itrivial
  ileft; ipureintro; rfl

/-- **A surviving compaction** (see the file header). -/
theorem dead_compact (rc : RCtx GF) (X : SrvDur) (mn mx : Nat) (hi' : w64)
    (hmn : rc.fx = true → ∀ k e, X.A.m.lookup k = some e → mn ≤ k) :
    deadCore γ rc i X ∗ monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗
      monoNatAuthOwn rc.dur.lat 1 (latIdxD X.lat) ∗ compLb rc mx ∗ latLb rc mx ⊢
      ∃ X' : SrvDur, deadCore γ rc i X' ∗
        ⌜X'.A = X.A.delete mn mx hi' ∧ X'.D = X.D ∧ X'.lat = X.lat ∧ X'.s = X.s ∧ X'.dp = X.dp ∧ X'.tp = X.tp⌝ := by
  iintro ⟨Hc, Hca, Hla, #Hcl, #Hll⟩
  unfold compLb latLb
  ihave %h1 := monoNatLbOwn_valid _ _ _ _ $$ Hca Hcl
  ihave %h2 := monoNatLbOwn_valid _ _ _ _ $$ Hla Hll
  unfold deadCore
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp⟩
  obtain ⟨⟨hlo1, hlo2, hlo3⟩, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩⟩ := Hp
  iexists { X with A := X.A.delete mn mx hi', lo := Max.max X.lo (mx + 1) }
  dsimp only
  iframe Ho Hdv Hlc Htc Hcc Hlat Htp Hdp
  ipureintro
  refine ⟨⟨⟨fun k e hk => ?_, fun k hk1 hk2 => ?_, fun hfx k e hk => ?_⟩, by omega, hvm, htd, hci,
    ⟨⟨fun d hd => ?_, hpd, by omega⟩, hcd, hq5a, hq5b⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [LogAbs.delete_m, crash_lookup_del] at hk
    split at hk
    · cases hk
    · exact hlo1 k e hk
  · rw [LogAbs.delete_m, crash_lookup_del, if_neg (by omega)]
    exact hlo2 k (by omega) hk2
  · rw [LogAbs.delete_m, crash_lookup_del] at hk
    split at hk
    · cases hk
    · have h1 := hmn hfx k e hk; have h2 := hlo3 hfx k e hk; omega
  · have := hdl d hd; have := hcd d hd; omega

/-! ## The next generation's file system -/

/-- What the three files' crash lemmas leave at the next generation's names (`L''`), their contents. -/
def nextFiles (L'' : GooseLocalGS GF) (J : Fs.Ino) (V' : Fs.Hist) (vr vs vn : Option GoString) : IProp GF :=
  iprop(DurFs.durFound (L := L'') (fRaft J) V'.now vr ∗ DurFs.durFoundTmp (L := L'') (fRaft J) V'.now ∗
    DurFs.durFound (L := L'') (fSnap J) V'.now vs ∗ DurFs.durFoundTmp (L := L'') (fSnap J) V'.now ∗
    DurFs.durFound (L := L'') (fN0 J) V'.now vn ∗ DurFs.durFoundTmp (L := L'') (fN0 J) V'.now)

/-- The durable phase names no local ghost state: the same at the next generation's heap. -/
theorem rsrvDur_gen (L' : GooseLocalGS GF) (K : HCluster GF) (j : Nat) (vr vs vn : Option GoString) :
    rsrvDur K j vr vs vn ⊢ rsrvDur (hG := ⟨hG.goose_globalGS, nextL L'⟩) K j vr vs vn := by
  with_unfolding_all exact .rfl

set_option maxHeartbeats 1000000 in
theorem srvShareP_gen (L' : GooseLocalGS GF) (K : HCluster GF) (j : Nat) :
    srvShareP K j ⊢ srvShareP (hG := ⟨hG.goose_globalGS, nextL L'⟩) K j := by
  with_unfolding_all exact .rfl

/-- **The next generation from the crash's files**: the crashed tree's shared view (`crashRest_treeWf`,
`crashRest_treeS`), split at the data directory. -/
theorem rgen_assemble (K : HCluster GF) (j : Nat) (R : Fs.Roots) (J : Fs.Ino) (L' : GooseLocalGS GF) (V' : Fs.Hist)
    (D : List Fs.Ino) (vr vs vn : Option GoString) (hR : Fs.RootsOk R) (hr : (rDir, J) ∈ R) :
    srvShareP K j ∗ Fs.osSharedInv (L := hG.goose_localGS) R ∗
      Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) D false V' ∗
      Fs.osInv (L := nextL L') ∗ nextFiles (nextL L') J V' vr vs vn ∗ rsrvDur K j vr vs vn ⊢
      |={⊤}=> rsrvGen (hG := ⟨hG.goose_globalGS, nextL L'⟩) K j := by
  iintro ⟨#Hsp, #Hsh, Hrest, #Hos', Hf, Hd⟩
  imod Fs.crashRest_treeWf (fun _ _ => True) hG.goose_localGS (nextL L') D false V' R ⊤ (fun _ _ => CoPset.mem_full)
    $$ Hsh Hrest with ⟨%hwf, Hrest⟩
  imod Fs.crashRest_treeS (fun _ _ => True) hG.goose_localGS (nextL L') D V' R ⊤ (fun _ _ => CoPset.mem_full)
    $$ Hsh Hrest with ⟨%hV', Ht', -⟩
  imod rShared_split (L := nextL L') R V' J ⊤ hR hr hwf (fun _ _ => CoPset.mem_full) $$ Ht'
    with ⟨#Hsh', Hcp, H1, H2, H3⟩
  ihave Hsp' := srvShareP_gen L' K j $$ Hsp
  ihave Hd' := rsrvDur_gen L' K j vr vs vn $$ Hd
  unfold nextFiles
  icases Hf with ⟨Hf1, Ht1, Hf2, Ht2, Hf3, Ht3⟩
  imodintro
  unfold rsrvGen
  iframe Hsp'
  iexists R, J, V', vr, vs, vn
  unfold fileGen
  iframe Hos' Hsh' Hcp H1 H2 H3 Hf1 Ht1 Hf2 Ht2 Hf3 Ht3 Hd'
  ipureintro; exact ⟨hV', hR, hr⟩

end crash

/-! ## The files taken by the crash lemmas -/

/-- The files `D` taken so far are named, in the data directory `J` of the new tree, at one of the names `bs`. -/
def takenAt (J : Fs.Ino) (bs : List GoString) (D : List Fs.Ino) (V' : Fs.Hist) : Prop :=
  ∀ i ∈ D, ∃ b ∈ bs, V'.now.entry J b = some (.file i)

theorem takenAt_nil (J : Fs.Ino) (V' : Fs.Hist) : takenAt J [] [] V' := fun _ h => by cases h

/-- A crash lemma's premise from `takenAt`. -/
theorem hD_of {R : Fs.Roots} (f : DurFs.DFile) (J : Fs.Ino) (bs : List GoString) (D : List Fs.Ino) (V' : Fs.Hist)
    (hfJ : f.J = J) (hwf : Fs.TreeWf R V'.now) (ht : takenAt J bs D V') (hb : f.b ∉ bs) (htb : f.tb ∉ bs) :
    ∀ i ∈ D, V'.now.entry f.J f.b ≠ some (.file i) ∧ V'.now.entry f.J f.tb ≠ some (.file i) :=
  rCrash_hD f D V' hwf (fun i hi => by
    obtain ⟨b, hb', he⟩ := ht i hi
    exact ⟨b, fun e => hb (e ▸ hb'), fun e => htb (e ▸ hb'), hfJ ▸ he⟩)

theorem takenAt_add (f : DurFs.DFile) (J : Fs.Ino) (bs : List GoString) (D D' : List Fs.Ino) (V' : Fs.Hist)
    (hfJ : f.J = J) (ht : takenAt J bs D V')
    (hD' : ∀ i ∈ D', V'.now.entry f.J f.b = some (.file i) ∨ V'.now.entry f.J f.tb = some (.file i)) :
    takenAt J (f.b :: f.tb :: bs) (D' ++ D) V' := by
  intro i hi
  rcases List.mem_append.1 hi with hi | hi
  · rcases hD' i hi with h | h
    · exact ⟨f.b, List.mem_cons_self, hfJ ▸ h⟩
    · exact ⟨f.tb, List.mem_cons_of_mem _ List.mem_cons_self, hfJ ▸ h⟩
  · obtain ⟨b, hb, he⟩ := ht i hi
    exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), he⟩

/-- The names' lists the crash wand's three lemmas build. -/
abbrev nN0 : List GoString := [go!"n0", go!".durable-n0"]
abbrev nRaftN0 : List GoString := [go!"raft", go!".durable-raft", go!"n0", go!".durable-n0"]
abbrev nSnapN0 : List GoString := [go!"snap", go!".durable-snap", go!"n0", go!".durable-n0"]

section crash'
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]


/-! ## Pure facts of the durable phase after a crash -/

theorem n0_unmarked {ns : Nat} {sn : DurFs.DurSt} {vn : Option GoString} (h : unmarked ns sn)
    (hv : vn = sn.cur ∨ sn.alt = some vn) : n0Of ns vn = none := by
  rcases hv with rfl | hv
  · exact h.1
  · exact h.2 _ hv

theorem n0_marked {ns : Nat} {sn : DurFs.DurSt} {vn : Option GoString} {n : Nat} (h : markedAt ns sn n)
    (hv : vn = sn.cur ∨ sn.alt = some vn) : n0Of ns vn = some n := by
  rcases hv with rfl | hv
  · exact h.1
  · rw [h.2] at hv; cases hv

theorem n0_marking {ns : Nat} {sn : DurFs.DurSt} {vn : Option GoString} {n : Nat} (h : marking ns sn n)
    (hv : vn = sn.cur ∨ sn.alt = some vn) : n0Of ns vn = some n ∨ n0Of ns vn = none := by
  rcases hv with rfl | hv
  · exact Or.inl h.1
  · exact Or.inr (h.2 _ hv)

theorem cur_of_alt_none {s : DurFs.DurSt} {v : Option GoString} (h : s.alt = none)
    (hv : v = s.cur ∨ s.alt = some v) : v = s.cur := by
  rcases hv with hv | hv
  · exact hv
  · rw [h] at hv; cases hv

/-- `dir/raft`'s part of `rstOk` from the store's crash lemma's committed image. -/
theorem rstOk_raft (v : Option GoString) (A : LogAbs) (S : StableAbs) (X : SrvDur) (h : imgHolds v ⟨A, S⟩)
    (hm : A.m = X.A.m) (hci : A.ci = X.A.ci) (hS : S = X.D) :
    ∃ I : DiskImg, I.Ok ∧ v = some (encImg I) ∧ (I.absL (W64 0)).m = X.A.m ∧ (I.absL (W64 0)).ci = X.A.ci ∧
      I.absS = X.D := by
  obtain ⟨I, hI, hv, he⟩ := h
  have h1 := congrArg DiskAbs.L he
  have h2 := congrArg DiskAbs.S he
  refine ⟨I, hI, hv, ?_, ?_, ?_⟩
  · have := congrArg LogAbs.m h1; rw [← hm]; exact this
  · have := congrArg LogAbs.ci h1; rw [← hci]; exact this
  · rw [← hS]; exact h2

/-- `latMatch` across `latEquiv`'s pure facts. -/
theorem latMatch_equiv (lat lat' : SnapLatest) (lt : SLat) (svs : List github_com.hashicorp.raft.Server)
    (hq : (lat = none ∧ lat' = none) ∨ ∃ m b m', lat = some (m, b) ∧ lat' = some (m', b) ∧ metaEquiv m m')
    (h : latMatch lat' lt svs) : latMatch lat lt svs := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨m, b, m', rfl, rfl, hv, hid, hidx, hterm, hpeers, hci, hsize⟩
  · exact h
  · rcases lt with _ | ⟨sm, b'⟩
    · exact h
    · obtain ⟨hb, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hs⟩ := h
      exact ⟨hb, ⟨hv ▸ h1, hid ▸ h2, hidx ▸ h3, hterm ▸ h4, hpeers ▸ h5, hci ▸ h6, hsize ▸ h7⟩, hs⟩

theorem snapHolds_equiv (v : Option GoString) (lat lat' : SnapLatest) (svs : List github_com.hashicorp.raft.Server)
    (hq : (lat = none ∧ lat' = none) ∨ ∃ m b m', lat = some (m, b) ∧ lat' = some (m', b) ∧ metaEquiv m m')
    (h : snapHolds v lat' svs) : snapHolds v lat svs := by
  obtain ⟨S, hS, hv, hm⟩ := h
  exact ⟨S, hS, hv, latMatch_equiv lat lat' S.latest svs hq hm⟩

theorem ndot_sub_top_diff (a b : String) (h : a ≠ b) : (↑(nroot.@a) : CoPset) ⊆ ⊤ \ ↑(nroot.@b) := by
  intro p hp
  have := mask_ndot_ne' nroot a b h _ hp
  rw [Iris.Std.LawfulSet.mem_diff] at this ⊢
  exact ⟨CoPset.mem_full, this.2⟩

/-! ## The phases' window families, refuted or taken -/

instance armedP_persistent (rg : RG) : Persistent (armedP (GF := GF) rg) := by
  unfold armedP; infer_instance

theorem rgWin_refute (K : HCluster GF) (j n : Nat) (rg : RG) (op : DiskOp) :
    winOf (rgWl K j n rg) (rgWs K j n rg) op ∗ dghostVar rg.γb (DFrac.own 1) (1 : Nat) ⊢ False := by
  cases op <;> unfold winOf rgWl rgWs armedP bootLend <;> iintro ⟨(⟨Ha, -⟩ | Hl), Hb⟩
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Ha Hb; exact absurd h (by decide)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hl Hb; exact absurd h (by decide)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Ha Hb; exact absurd h (by decide)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hl Hb; exact absurd h (by decide)

theorem rgQc_refute (K : HCluster GF) (j n : Nat) (rg : RG) (m : SnapshotMeta) (b : List w8) :
    rgQc K j n rg m b ∗ dghostVar rg.γb (DFrac.own 1) (1 : Nat) ⊢ False := by
  unfold rgQc armedP
  iintro ⟨⟨Ha, -⟩, Hb⟩
  ihave %h := dghostVar_agree _ _ _ _ _ $$ Ha Hb; exact absurd h (by decide)

theorem rgWl_armed (K : HCluster GF) (j n : Nat) (rg : RG) (op : LogOp) :
    rgWl K j n rg op ∗ armedP rg ⊢ logWin (K.γs n) (rcW K n rg.dn) (sidJ j) op := by
  unfold rgWl armedP bootLend
  iintro ⟨(⟨-, H⟩ | Hl), Ha⟩
  · iexact H
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hl Ha; exact absurd h (by decide)

theorem rgWs_armed (K : HCluster GF) (j n : Nat) (rg : RG) (op : StableOp) :
    rgWs K j n rg op ∗ armedP rg ⊢ stWin (K.γs n) (rcW K n rg.dn) (sidJ j) op := by
  unfold rgWs armedP bootLend
  iintro ⟨(⟨-, H⟩ | Hl), Ha⟩
  · iexact H
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hl Ha; exact absurd h (by decide)

/-! ## The stores' crashes, at the generation's names -/

/-- **`dir/raft`'s crash, with the views, the bootstrap done** (`γb` at `1`: the windows refuted; `Wf` held). -/
theorem rg_disk_b1 (K : HCluster GF) (j n : Nat) (rg : RG) (g : DiskGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
    (hwf : Fs.TreeWf rg.R V'.now) (ht : takenAt rg.J bs Dl V') (hb : go!"raft" ∉ bs) (hb' : go!".durable-raft" ∉ bs) (A : LogAbs) (S : StableAbs) :
    rgDisk K j n rg g ∗ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ £ 1 ∗
      DurFs.durInv (L := hG.goose_localGS) rg.dr (fRaft rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.dr ∗
      Fs.osSharedInv (L := hG.goose_localGS) rg.R ∗ diskOwnL g A ∗ diskOwnS g S ∗
      Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) Dl false V' ∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) ∗ token rg.γF ⊢ |={⊤}=>
      (∃ (v : Option GoString) (D' : List Fs.Ino), ⌜takenAt rg.J (go!"raft" :: go!".durable-raft" :: bs) (D' ++ Dl) V'⌝ ∗
        DurFs.durFound (L := nextL L') (fRaft rg.J) V'.now v ∗ DurFs.durFoundTmp (L := nextL L') (fRaft rg.J) V'.now ∗
        Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) (D' ++ Dl) false V' ∗ ⌜imgHolds v ⟨A, S⟩⌝) ∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) ∗ token rg.γF := by
  unfold rgDisk
  iintro ⟨⟨%hg, #Hdi, Htk⟩, #Hcr, Hlc, #Hdur, Hdc, #Hsh, HA, HS, Hrest, Hb, HF⟩
  obtain ⟨hgd, hgf, hgR⟩ := hg
  rcases g with ⟨γd, f, R, γl, γs, γw, γk⟩
  simp only at hgd hgf hgR
  subst hgd hgf hgR
  imod diskCrash (fun _ _ => True) (nextL L') ⟨rg.dr, fRaft rg.J, rg.R, γl, γs, γw, γk⟩ _ _ _ Dl false V' A S
    (hD_of (fRaft rg.J) rg.J bs Dl V' rfl hwf ht hb hb') $$ Hdi Hcr Htk Hlc Hdur Hdc Hsh HA HS Hrest
    with ⟨%v, %D', %hD', Hf, Ht, Hrest, Hw⟩
  icases Hw with (%hi | ⟨%op, Hw, -⟩ | HF')
  · imodintro; iframe Hb HF; iexists v, D'; iframe Hf Ht Hrest
    ipureintro; exact ⟨takenAt_add (fRaft rg.J) rg.J bs Dl D' V' rfl ht hD', hi⟩
  · iexfalso; iapply rgWin_refute K j n rg op; iframe Hw Hb
  · iexfalso; iapply token_exclusive $$ HF HF'

/-- **`dir/raft`'s crash, without the views** (the first start before the bootstrap: the contents do not matter). -/
theorem rg_disk_nv (K : HCluster GF) (j n : Nat) (rg : RG) (g : DiskGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
    (hwf : Fs.TreeWf rg.R V'.now) (ht : takenAt rg.J bs Dl V') (hb : go!"raft" ∉ bs) (hb' : go!".durable-raft" ∉ bs) :
    rgDisk K j n rg g ∗ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ £ 1 ∗
      DurFs.durInv (L := hG.goose_localGS) rg.dr (fRaft rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.dr ∗
      Fs.osSharedInv (L := hG.goose_localGS) rg.R ∗ Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) Dl false V' ⊢ |={⊤}=> ∃ (v : Option GoString) (D' : List Fs.Ino), ⌜takenAt rg.J (go!"raft" :: go!".durable-raft" :: bs) (D' ++ Dl) V'⌝ ∗
        DurFs.durFound (L := nextL L') (fRaft rg.J) V'.now v ∗ DurFs.durFoundTmp (L := nextL L') (fRaft rg.J) V'.now ∗
        Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) (D' ++ Dl) false V' := by
  unfold rgDisk
  iintro ⟨⟨%hg, #Hdi, Htk⟩, #Hcr, Hlc, #Hdur, Hdc, #Hsh, Hrest⟩
  obtain ⟨hgd, hgf, hgR⟩ := hg
  rcases g with ⟨γd, f, R, γl, γs, γw, γk⟩
  simp only at hgd hgf hgR
  subst hgd hgf hgR
  imod diskCrash_nv (fun _ _ => True) (nextL L') ⟨rg.dr, fRaft rg.J, rg.R, γl, γs, γw, γk⟩ _ _ _ Dl false V'
    (hD_of (fRaft rg.J) rg.J bs Dl V' rfl hwf ht hb hb') $$ Hdi Hcr Htk Hlc Hdur Hdc Hsh Hrest
    with ⟨%v, %D', %hD', Hf, Ht, Hrest⟩
  imodintro; iexists v, D'; iframe Hf Ht Hrest
  ipureintro; exact takenAt_add (fRaft rg.J) rg.J bs Dl D' V' rfl ht hD'

/-- **`dir/raft`'s crash, armed** (raft's windows; `Wf` held). -/
theorem rg_disk_armed (K : HCluster GF) (j n : Nat) (rg : RG) (g : DiskGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
    (hwf : Fs.TreeWf rg.R V'.now) (ht : takenAt rg.J bs Dl V') (hb : go!"raft" ∉ bs) (hb' : go!".durable-raft" ∉ bs) (A : LogAbs) (S : StableAbs) :
    rgDisk K j n rg g ∗ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ £ 1 ∗
      DurFs.durInv (L := hG.goose_localGS) rg.dr (fRaft rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.dr ∗
      Fs.osSharedInv (L := hG.goose_localGS) rg.R ∗ diskOwnL g A ∗ diskOwnS g S ∗
      Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) Dl false V' ∗
      armedP rg ∗ token rg.γF ⊢ |={⊤}=>
      (∃ (v : Option GoString) (D' : List Fs.Ino), ⌜takenAt rg.J (go!"raft" :: go!".durable-raft" :: bs) (D' ++ Dl) V'⌝ ∗
        DurFs.durFound (L := nextL L') (fRaft rg.J) V'.now v ∗ DurFs.durFoundTmp (L := nextL L') (fRaft rg.J) V'.now ∗
        Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) (D' ++ Dl) false V' ∗ (⌜imgHolds v ⟨A, S⟩⌝ ∨
        ∃ op : DiskOp, winOf (logWin (K.γs n) (rcW K n rg.dn) (sidJ j)) (stWin (K.γs n) (rcW K n rg.dn) (sidJ j)) op ∗
          ⌜imgHolds v (op.apply ⟨A, S⟩)⌝)) ∗ token rg.γF := by
  unfold rgDisk
  iintro ⟨⟨%hg, #Hdi, Htk⟩, #Hcr, Hlc, #Hdur, Hdc, #Hsh, HA, HS, Hrest, #Hb, HF⟩
  obtain ⟨hgd, hgf, hgR⟩ := hg
  rcases g with ⟨γd, f, R, γl, γs, γw, γk⟩
  simp only at hgd hgf hgR
  subst hgd hgf hgR
  imod diskCrash (fun _ _ => True) (nextL L') ⟨rg.dr, fRaft rg.J, rg.R, γl, γs, γw, γk⟩ _ _ _ Dl false V' A S
    (hD_of (fRaft rg.J) rg.J bs Dl V' rfl hwf ht hb hb') $$ Hdi Hcr Htk Hlc Hdur Hdc Hsh HA HS Hrest
    with ⟨%v, %D', %hD', Hf, Ht, Hrest, Hw⟩
  icases Hw with (%hi | ⟨%op, Hw, %hi⟩ | HF')
  · imodintro; iframe HF; iexists v, D'; iframe Hf Ht Hrest
    isplitl []
    · ipureintro; exact takenAt_add (fRaft rg.J) rg.J bs Dl D' V' rfl ht hD'
    ileft; ipureintro; exact hi
  · imodintro; iframe HF; iexists v, D'; iframe Hf Ht Hrest
    isplitl []
    · ipureintro; exact takenAt_add (fRaft rg.J) rg.J bs Dl D' V' rfl ht hD'
    iright; iexists op
    isplitl [Hw]
    · cases op
      · unfold winOf; iapply rgWl_armed K j n rg; iframe Hw Hb
      · unfold winOf; iapply rgWs_armed K j n rg; iframe Hw Hb
    · ipureintro; exact hi
  · iexfalso; iapply token_exclusive $$ HF HF'

/-- **`dir/snap`'s crash, with the view, the bootstrap done** (the close window refuted; `Wf` held). -/
theorem rg_snaps_b1 (K : HCluster GF) (j n : Nat) (rg : RG) (gs : SnapGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
    (hwf : Fs.TreeWf rg.R V'.now) (ht : takenAt rg.J bs Dl V') (hb : go!"snap" ∉ bs) (hb' : go!".durable-snap" ∉ bs) (lat : SnapLatest) :
    rgSnaps K j n rg gs ∗ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ £ 1 ∗
      DurFs.durInv (L := hG.goose_localGS) rg.ds (fSnap rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.ds ∗
      Fs.osSharedInv (L := hG.goose_localGS) rg.R ∗ snapsOwn gs lat ∗
      Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) Dl false V' ∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) ∗ token rg.γFs ⊢ |={⊤}=>
      (∃ (v : Option GoString) (D' : List Fs.Ino), ⌜takenAt rg.J (go!"snap" :: go!".durable-snap" :: bs) (D' ++ Dl) V'⌝ ∗
        DurFs.durFound (L := nextL L') (fSnap rg.J) V'.now v ∗ DurFs.durFoundTmp (L := nextL L') (fSnap rg.J) V'.now ∗
        Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) (D' ++ Dl) false V' ∗ ∃ svs : List github_com.hashicorp.raft.Server, ⌜snapHolds v lat svs⌝ ∗ latSrvs lat svs) ∗
      dghostVar rg.γb (DFrac.own 1) (1 : Nat) ∗ token rg.γFs := by
  unfold rgSnaps
  iintro ⟨⟨%hg, #Hdi, Htk⟩, #Hcr, Hlc, #Hdur, Hdc, #Hsh, HA, Hrest, Hb, HF⟩
  obtain ⟨hgd, hgf, hgR⟩ := hg
  rcases gs with ⟨γd, f, R, γl, γw, γk⟩
  simp only at hgd hgf hgR
  subst hgd hgf hgR
  imod snapsCrash (fun _ _ => True) (nextL L') ⟨rg.ds, fSnap rg.J, rg.R, γl, γw, γk⟩ _ _ Dl false V' lat
    (hD_of (fSnap rg.J) rg.J bs Dl V' rfl hwf ht hb hb') $$ Hdi Hcr Htk Hlc Hdur Hdc Hsh HA Hrest
    with ⟨%v, %D', %hD', Hf, Ht, Hrest, Hw⟩
  icases Hw with (⟨%svs, %hs, #Hl⟩ | ⟨%m, %b, Hq, -⟩ | HF')
  · imodintro; iframe Hb HF; iexists v, D'; iframe Hf Ht Hrest
    isplitl []
    · ipureintro; exact takenAt_add (fSnap rg.J) rg.J bs Dl D' V' rfl ht hD'
    iexists svs; iframe Hl; ipureintro; exact hs
  · iexfalso; iapply rgQc_refute K j n rg m b; iframe Hq Hb
  · iexfalso; iapply token_exclusive $$ HF HF'

/-- **`dir/snap`'s crash, without the view.** -/
theorem rg_snaps_nv (K : HCluster GF) (j n : Nat) (rg : RG) (gs : SnapGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
    (hwf : Fs.TreeWf rg.R V'.now) (ht : takenAt rg.J bs Dl V') (hb : go!"snap" ∉ bs) (hb' : go!".durable-snap" ∉ bs) :
    rgSnaps K j n rg gs ∗ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ £ 1 ∗
      DurFs.durInv (L := hG.goose_localGS) rg.ds (fSnap rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.ds ∗
      Fs.osSharedInv (L := hG.goose_localGS) rg.R ∗ Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) Dl false V' ⊢ |={⊤}=> ∃ (v : Option GoString) (D' : List Fs.Ino), ⌜takenAt rg.J (go!"snap" :: go!".durable-snap" :: bs) (D' ++ Dl) V'⌝ ∗
        DurFs.durFound (L := nextL L') (fSnap rg.J) V'.now v ∗ DurFs.durFoundTmp (L := nextL L') (fSnap rg.J) V'.now ∗
        Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) (D' ++ Dl) false V' := by
  unfold rgSnaps
  iintro ⟨⟨%hg, #Hdi, Htk⟩, #Hcr, Hlc, #Hdur, Hdc, #Hsh, Hrest⟩
  obtain ⟨hgd, hgf, hgR⟩ := hg
  rcases gs with ⟨γd, f, R, γl, γw, γk⟩
  simp only at hgd hgf hgR
  subst hgd hgf hgR
  imod snapsCrash_nv (fun _ _ => True) (nextL L') ⟨rg.ds, fSnap rg.J, rg.R, γl, γw, γk⟩ _ _ Dl false V'
    (hD_of (fSnap rg.J) rg.J bs Dl V' rfl hwf ht hb hb') $$ Hdi Hcr Htk Hlc Hdur Hdc Hsh Hrest
    with ⟨%v, %D', %hD', Hf, Ht, Hrest⟩
  imodintro; iexists v, D'; iframe Hf Ht Hrest
  ipureintro; exact takenAt_add (fSnap rg.J) rg.J bs Dl D' V' rfl ht hD'

/-- **`dir/snap`'s crash, armed** (raft's close obligation; `Wf` held). -/
theorem rg_snaps_armed (K : HCluster GF) (j n : Nat) (rg : RG) (gs : SnapGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
    (hwf : Fs.TreeWf rg.R V'.now) (ht : takenAt rg.J bs Dl V') (hb : go!"snap" ∉ bs) (hb' : go!".durable-snap" ∉ bs) (lat : SnapLatest) :
    rgSnaps K j n rg gs ∗ crashed (hC := hG.goose_localGS.goose_crashGS) ∗ £ 1 ∗
      DurFs.durInv (L := hG.goose_localGS) rg.ds (fSnap rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.ds ∗
      Fs.osSharedInv (L := hG.goose_localGS) rg.R ∗ snapsOwn gs lat ∗
      Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) Dl false V' ∗ token rg.γFs ⊢ |={⊤}=>
      (∃ (v : Option GoString) (D' : List Fs.Ino), ⌜takenAt rg.J (go!"snap" :: go!".durable-snap" :: bs) (D' ++ Dl) V'⌝ ∗
        DurFs.durFound (L := nextL L') (fSnap rg.J) V'.now v ∗ DurFs.durFoundTmp (L := nextL L') (fSnap rg.J) V'.now ∗
        Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) (D' ++ Dl) false V' ∗ ((∃ svs : List github_com.hashicorp.raft.Server, ⌜snapHolds v lat svs⌝ ∗ latSrvs lat svs) ∨
        ∃ (m : SnapshotMeta) (b : List w8), rgQc K j n rg m b ∗ ⌜b.length < 2 ^ 63⌝ ∗
          ∃ svs : List github_com.hashicorp.raft.Server, ⌜snapHolds v (newerSnap lat m b) svs⌝ ∗
            latSrvs (newerSnap lat m b) svs)) ∗ token rg.γFs := by
  unfold rgSnaps
  iintro ⟨⟨%hg, #Hdi, Htk⟩, #Hcr, Hlc, #Hdur, Hdc, #Hsh, HA, Hrest, HF⟩
  obtain ⟨hgd, hgf, hgR⟩ := hg
  rcases gs with ⟨γd, f, R, γl, γw, γk⟩
  simp only at hgd hgf hgR
  subst hgd hgf hgR
  imod snapsCrash (fun _ _ => True) (nextL L') ⟨rg.ds, fSnap rg.J, rg.R, γl, γw, γk⟩ _ _ Dl false V' lat
    (hD_of (fSnap rg.J) rg.J bs Dl V' rfl hwf ht hb hb') $$ Hdi Hcr Htk Hlc Hdur Hdc Hsh HA Hrest
    with ⟨%v, %D', %hD', Hf, Ht, Hrest, Hw⟩
  icases Hw with (Hw | Hw | HF')
  · imodintro; iframe HF; iexists v, D'; iframe Hf Ht Hrest
    isplitl []
    · ipureintro; exact takenAt_add (fSnap rg.J) rg.J bs Dl D' V' rfl ht hD'
    ileft; iexact Hw
  · imodintro; iframe HF; iexists v, D'; iframe Hf Ht Hrest
    isplitl []
    · ipureintro; exact takenAt_add (fSnap rg.J) rg.J bs Dl D' V' rfl ht hD'
    iright; iexact Hw
  · iexfalso; iapply token_exclusive $$ HF HF'

/-! ## The armed phase's crash -/

/-- `dir/raft` and `dir/snap`'s crash results at the next generation's names. -/
def storesOut (L' : GooseLocalGS GF) (J : Fs.Ino) (V' : Fs.Hist) (vr vs : Option GoString) (D : List Fs.Ino) :
    IProp GF :=
  iprop(DurFs.durFound (L := nextL L') (fRaft J) V'.now vr ∗ DurFs.durFoundTmp (L := nextL L') (fRaft J) V'.now ∗
    DurFs.durFound (L := nextL L') (fSnap J) V'.now vs ∗ DurFs.durFoundTmp (L := nextL L') (fSnap J) V'.now ∗
    Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) D false V')

/-- `rstOk`'s `dir/raft` part. -/
def rstRaft (vr : Option GoString) (X : SrvDur) : Prop :=
  ∃ I : DiskImg, I.Ok ∧ vr = some (encImg I) ∧ (I.absL (W64 0)).m = X.A.m ∧ (I.absL (W64 0)).ci = X.A.ci ∧
    I.absS = X.D

/-- A log write's `pendStoreOk` from the window's op (`pendLogOk`), the image after the op; a discard's needs the
store emptied (`hdisc`: not given by `pendLogOk`, REQUESTS R6). -/
theorem pendStoreOk_log (p : Pend) (s : SState) (X : SrvDur) (o : LogOp) (hp : pendLogOk s p o)
    (hdisc : ∀ d, p = .discard d → ((DiskOp.log o).apply ⟨X.A, X.D⟩).L.m = ∅) :
    pendStoreOk p s X ((DiskOp.log o).apply ⟨X.A, X.D⟩).L ((DiskOp.log o).apply ⟨X.A, X.D⟩).S := by
  cases p with
  | app es => simp only [pendLogOk] at hp; subst hp; exact ⟨rfl, rfl, rfl⟩
  | cfg e k q => simp only [pendLogOk] at hp; subst hp; exact ⟨rfl, rfl, rfl⟩
  | trunc prev pt ents lci j snd => simp only [pendLogOk] at hp; subst hp; exact ⟨rfl, rfl, rfl⟩
  | fstore prev pt ents lci j lc snd =>
    simp only [pendLogOk] at hp; subst hp; exact ⟨rfl, rfl, rfl⟩
  | discard d => obtain ⟨mn, mx, ho⟩ := hp; subst ho; exact ⟨hdisc d rfl, rfl, rfl⟩
  | vote c li lt => exact absurd hp id
  | term tp => exact absurd hp id

/-- A stable store write's `pendStoreOk` from the window's op (`pendStOk`). -/
theorem pendStoreOk_stab (p : Pend) (s : SState) (X : SrvDur) (o : StableOp) (hp : pendStOk s p o) :
    pendStoreOk p s X ((DiskOp.stab o).apply ⟨X.A, X.D⟩).L ((DiskOp.stab o).apply ⟨X.A, X.D⟩).S := by
  cases p with
  | vote c li lt => simp only [pendStOk] at hp; subst hp; exact ⟨rfl, rfl, rfl⟩
  | term tp =>
    cases tp with
    | set t => simp only [pendStOk] at hp; subst hp; exact ⟨rfl, rfl, rfl⟩
    | elect => simp only [pendStOk] at hp; subst hp; exact ⟨rfl, rfl, rfl⟩
  | app es => exact absurd hp id
  | cfg e k q => exact absurd hp id
  | trunc prev pt ents lci j snd => exact absurd hp id
  | fstore prev pt ents lci j lc snd => exact absurd hp id
  | discard d => exact absurd hp id

/-- A write of a stable integer to the value it reads as (`getD 0`) changes neither `voteMatches` nor `termDurOk`. -/
theorem noop_ints (D : StableAbs) (s : SState) (tp : Option TermPend) (kb : List w8) (w : w64)
    (hD : (D.ints.lookup kb).getD (W64 0) = w) :
    (voteMatches { D with ints := D.ints.insert kb w } s ↔ voteMatches D s) ∧
      (termDurOk { D with ints := D.ints.insert kb w } s tp ↔ termDurOk D s tp) := by
  have e : ∀ k, ((D.ints.insert kb w).lookup k).getD (W64 0) = (D.ints.lookup k).getD (W64 0) := by
    intro k
    show ((<[kb := w]> D.ints) !! k).getD (W64 0) = (D.ints !! k).getD (W64 0)
    rw [GMap.lookup_insert_eq_iff]
    by_cases h : kb = k
    · subst h; rw [if_pos rfl]; exact hD.symm
    · rw [if_neg h]
  unfold voteMatches termDurOk
  simp only [e]
  first | exact ⟨Iff.rfl, Iff.rfl⟩ | exact ⟨trivial, trivial⟩ | trivial

theorem snapWin_rcOf (K : HCluster GF) (n : Nat) (g : DiskGen) (gs : SnapGen) (alb : GName) (dn : DurNames) (i : SID)
    (m : SnapshotMeta) (b : List w8) :
    snapWin (K.γs n) (rcW K n dn) i m b ⊢ snapWin (K.γs n) (rcOf K n g gs alb dn) i m b := by
  with_unfolding_all exact .rfl

theorem logWin_rcOf (K : HCluster GF) (n : Nat) (g : DiskGen) (gs : SnapGen) (alb : GName) (dn : DurNames) (i : SID)
    (o : LogOp) : logWin (K.γs n) (rcW K n dn) i o ⊢ logWin (K.γs n) (rcOf K n g gs alb dn) i o := by
  with_unfolding_all exact .rfl

theorem stWin_rcOf (K : HCluster GF) (n : Nat) (g : DiskGen) (gs : SnapGen) (alb : GName) (dn : DurNames) (i : SID)
    (o : StableOp) : stWin (K.γs n) (rcW K n dn) i o ⊢ stWin (K.γs n) (rcOf K n g gs alb dn) i o := by
  with_unfolding_all exact .rfl

/-- **A surviving store write of raft's** (the log's or the stable store's window): `dead_fire` with the image's
`pendStoreOk`, a compaction (`dead_compact`), or a write lending nothing (a no-op integer write; the vote's
`LastVoteCand`). -/
theorem dead_winfire [ReceiptBoundLe GF (2 ^ 62)] (K : HCluster GF) (j n : Nat) (rg : RG) (g : DiskGen) (gs : SnapGen)
    (alb : GName) (X : SrvDur) (op : DiskOp) (v : Option GoString) (h : imgHolds v (op.apply ⟨X.A, X.D⟩)) :
    Inv (K.γs n) ∗ imgFree (K.γs n) (nroot .@ "hraftimg") (sidJ j) ∗ srvDead (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X ∗
      monoNatAuthOwn (rcOf K n g gs alb rg.dn).dur.comp (1 : Qp).half X.c ∗
      monoNatAuthOwn (rcOf K n g gs alb rg.dn).dur.lat 1 (latIdxD X.lat) ∗
      winOf (logWin (K.γs n) (rcW K n rg.dn) (sidJ j)) (stWin (K.γs n) (rcW K n rg.dn) (sidJ j)) op ⊢ |={⊤}=>
      ∃ X' : SrvDur, deadCore (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X' ∗ ⌜X'.lat = X.lat ∧ rstRaft v X'⌝ := by
  iintro ⟨#HI, #HIF, Hd, Hca, Hla, Hw⟩
  cases op with
  | log o =>
    unfold winOf
    ihave Hw := logWin_rcOf K n g gs alb rg.dn (sidJ j) o $$ Hw
    unfold logWin
    icases Hw with (⟨%s, %p, %hp, #Hdl, Hwr⟩ | ⟨%mn, %mx, %ho, -, #Hcl, #Hll, -, #Hmn⟩)
    · ihave ⟨Hd, Hwr, %hde⟩ := dead_discard_empty (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X s p o rfl hp
        $$ [Hd Hwr Hdl]
      · iframe Hd Hwr Hdl
      have hst := pendStoreOk_log p s X o hp
        (fun d hd => by obtain ⟨mn, mx, ho, he⟩ := hde d hd; subst ho; exact he)
      imod (dead_fire (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) (E := ⊤) (fun _ _ => CoPset.mem_full)
          (nroot .@ "hraftimg") ⟨fun _ _ => CoPset.mem_full, by unfold gprotN; solve_ndisj⟩ p s X _ _ hst)
        $$ [HI HIF Hd Hwr] with ⟨%X', Hc, %hX'⟩
      · iframe HI HIF Hd Hwr
      imodintro; iexists X'; iframe Hc
      ipureintro
      exact ⟨hX'.2.2.2, rstOk_raft v _ _ X' h hX'.1.symm hX'.2.1.symm hX'.2.2.1.symm⟩
    · subst ho
      unfold srvDead
      icases Hd with ⟨Hc, -, -, Hloa⟩
      ihave ⟨Hc, -, %hmn⟩ := dead_compact_lo (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X mn rfl $$ [Hc Hloa Hmn]
      · iframe Hc Hloa Hmn
      ihave ⟨%X', Hc, %hX'⟩ := dead_compact (K.γs n) (sidJ j) (rcOf K n g gs alb rg.dn) X mn mx
        (maxKey (LogAbs.del X.A.m mn mx)) (fun _ => hmn) $$ [Hc Hca Hla Hcl Hll]
      · iframe Hc Hca Hla Hcl Hll
      imodintro; iexists X'; iframe Hc
      ipureintro
      obtain ⟨hA, hD, hl, -⟩ := hX'
      exact ⟨hl, rstOk_raft v _ _ X' h (by rw [hA]) (by rw [hA]) hD.symm⟩
  | stab o =>
    unfold winOf
    ihave Hw := stWin_rcOf K n g gs alb rg.dn (sidJ j) o $$ Hw
    unfold stWin
    icases Hw with (⟨%s, %p, %hp, Hwr⟩ | ⟨%vb, %s, %ho, Hq, Hx, Hro⟩ | ⟨%kb, %w, %D, %gg, %hkw, Hsq, -⟩)
    · have hst := pendStoreOk_stab p s X o hp
      imod (dead_fire (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) (E := ⊤) (fun _ _ => CoPset.mem_full)
          (nroot .@ "hraftimg") ⟨fun _ _ => CoPset.mem_full, by unfold gprotN; solve_ndisj⟩ p s X _ _ hst)
        $$ [HI HIF Hd Hwr] with ⟨%X', Hc, %hX'⟩
      · iframe HI HIF Hd Hwr
      imodintro; iexists X'; iframe Hc
      ipureintro
      exact ⟨hX'.2.2.2, rstOk_raft v _ _ X' h hX'.1.symm hX'.2.1.symm hX'.2.2.1.symm⟩
    · obtain ⟨ho, hvt⟩ := ho
      subst ho
      ihave HW : iprop(stWin (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) (.set (go!"LastVoteCand" : List w8) vb))
        $$ [Hq Hx Hro]
      · iunfold stWin; iright; ileft; iexists vb, s; iframe Hq Hx Hro; ipureintro; exact ⟨rfl, hvt⟩
      ihave ⟨%X', Hc, %hX'⟩ := dead_voteCand (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X vb $$ [Hd HW]
      · iframe Hd HW
      imodintro; iexists X'; iframe Hc
      ipureintro
      obtain ⟨hl, hA, hD⟩ := hX'
      exact ⟨hl, rstOk_raft v _ _ X' h (by rw [hA]) (by rw [hA]) hD.symm⟩
    · obtain ⟨ho, hkv, -⟩ := hkw
      subst ho
      unfold srvDead
      icases Hd with ⟨Hc, -, Hst, -⟩
      unfold stVq
      icombine Hst Hsq gives %hag
      have hDX : X.D = D := (Prod.mk.inj hag.2).1
      subst hDX
      have hno := noop_ints X.D X.s X.tp kb w hkv
      imodintro
      iexists { X with D := { X.D with ints := X.D.ints.insert kb w } }
      unfold deadCore
      icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp⟩
      dsimp only
      iframe Ho Hdv Hlc Htc Hcc Hlat Htp Hdp
      ipureintro
      obtain ⟨hlo, hlc, hvm, htd, hrest⟩ := Hp
      exact ⟨⟨hlo, hlc, hno.1.2 hvm, hno.2.2 htd, hrest⟩, rfl, rstOk_raft v _ _ _ h rfl rfl rfl⟩

/-- **A surviving store write after an install's `Close` fired** (`dead_snapfire`'s second case: `deadCore` and
the pending-write half at `none`): a window lending `winRes` contradicts it; a compaction fires. -/
theorem dead_winfire_inst [ReceiptBoundLe GF (2 ^ 62)] (K : HCluster GF) (j n : Nat) (rg : RG) (g : DiskGen) (gs : SnapGen)
    (alb : GName) (X : SrvDur) (op : DiskOp) (v : Option GoString) (h : imgHolds v (op.apply ⟨X.A, X.D⟩)) :
    deadCore (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X ∗
      ghostVar (rcOf K n g gs alb rg.dn).dur.pw (1 : Qp).half (none : Option Pend) ∗
      ghostVar (rcOf K n g gs alb rg.dn).dur.st (1 : Qp).half (X.D, X.A.staged) ∗
      ghostVar (rcOf K n g gs alb rg.dn).dur.sv (1 : Qp).half (X.s, X.tp, (none : Option DiscPend)) ∗
      monoNatAuthOwn (rcOf K n g gs alb rg.dn).dur.lo 1 X.lo ∗
      monoNatAuthOwn (rcOf K n g gs alb rg.dn).dur.comp (1 : Qp).half X.c ∗
      monoNatAuthOwn (rcOf K n g gs alb rg.dn).dur.lat 1 (latIdxD X.lat) ∗
      winOf (logWin (K.γs n) (rcW K n rg.dn) (sidJ j)) (stWin (K.γs n) (rcW K n rg.dn) (sidJ j)) op ⊢ |={⊤}=>
      ∃ X' : SrvDur, deadCore (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X' ∗ ⌜X'.lat = X.lat ∧ rstRaft v X'⌝ := by
  iintro ⟨Hc, Hpw, Hst, Hsv, Hloa, Hca, Hla, Hw⟩
  cases op with
  | log o =>
    unfold winOf
    ihave Hw := logWin_rcOf K n g gs alb rg.dn (sidJ j) o $$ Hw
    unfold logWin
    icases Hw with (⟨%s, %p, %hp, -, Hwr⟩ | ⟨%mn, %mx, %ho, -, #Hcl, #Hll, -, #Hmn⟩)
    · unfold winRes
      icases Hwr with ⟨Hpw', -⟩
      iexfalso; iapply pwWin_none _ _ p _ $$ [Hpw' Hpw]; iframe
    · subst ho
      ihave ⟨Hc, -, %hmn⟩ := dead_compact_lo (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X mn rfl $$ [Hc Hloa Hmn]
      · iframe Hc Hloa Hmn
      ihave ⟨%X', Hc, %hX'⟩ := dead_compact (K.γs n) (sidJ j) (rcOf K n g gs alb rg.dn) X mn mx
        (maxKey (LogAbs.del X.A.m mn mx)) (fun _ => hmn) $$ [Hc Hca Hla Hcl Hll]
      · iframe Hc Hca Hla Hcl Hll
      imodintro; iexists X'; iframe Hc
      ipureintro
      obtain ⟨hA, hD, hl, -⟩ := hX'
      exact ⟨hl, rstOk_raft v _ _ X' h (by rw [hA]) (by rw [hA]) hD.symm⟩
  | stab o =>
    unfold winOf
    ihave Hw := stWin_rcOf K n g gs alb rg.dn (sidJ j) o $$ Hw
    unfold stWin
    icases Hw with (⟨%s, %p, %hp, Hwr⟩ | ⟨%vb, %s, %ho, Hq, Hx, Hro⟩ | ⟨%kb, %w, %D, %gg, %hkw, Hsq, -⟩)
    · unfold winRes
      icases Hwr with ⟨Hpw', -⟩
      iexfalso; iapply pwWin_none _ _ p _ $$ [Hpw' Hpw]; iframe
    · obtain ⟨ho, hvt⟩ := ho
      subst ho
      ihave HW : iprop(stWin (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) (.set (go!"LastVoteCand" : List w8) vb))
        $$ [Hq Hx Hro]
      · iunfold stWin; iright; ileft; iexists vb, s; iframe Hq Hx Hro; ipureintro; exact ⟨rfl, hvt⟩
      ihave ⟨%X', Hc, %hX'⟩ := dead_voteCandV (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X none vb $$ [Hc Hsv HW]
      · iframe Hc Hsv HW
      imodintro; iexists X'; iframe Hc
      ipureintro
      obtain ⟨hl, hA, hD⟩ := hX'
      exact ⟨hl, rstOk_raft v _ _ X' h (by rw [hA]) (by rw [hA]) hD.symm⟩
    · obtain ⟨ho, hkv, -⟩ := hkw
      subst ho
      unfold stVq
      icombine Hst Hsq gives %hag
      have hDX : X.D = D := (Prod.mk.inj hag.2).1
      subst hDX
      have hno := noop_ints X.D X.s X.tp kb w hkv
      imodintro
      iexists { X with D := { X.D with ints := X.D.ints.insert kb w } }
      unfold deadCore
      icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp⟩
      dsimp only
      iframe Ho Hdv Hlc Htc Hcc Hlat Htp Hdp
      ipureintro
      obtain ⟨hlo, hlc, hvm, htd, hrest⟩ := Hp
      exact ⟨⟨hlo, hlc, hno.1.2 hvm, hno.2.2 htd, hrest⟩, rfl, rstOk_raft v _ _ _ h rfl rfl rfl⟩

/-- **`dir/raft`'s crash outcome on the dead state** (committed, or a window fired), from `srvDead` or from
`dead_snapfire`'s install case. -/
theorem disk_out [ReceiptBoundLe GF (2 ^ 62)] (K : HCluster GF) (j n : Nat) (rg : RG) (g : DiskGen) (gs : SnapGen)
    (alb : GName) (X : SrvDur) (A : LogAbs) (S : StableAbs) (v : Option GoString) (hA : X.A = A) (hS : X.D = S) :
    Inv (K.γs n) ∗ imgFree (K.γs n) (nroot .@ "hraftimg") (sidJ j) ∗
      (srvDead (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X ∨
        deadCore (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X ∗
          ghostVar (rcOf K n g gs alb rg.dn).dur.pw (1 : Qp).half (none : Option Pend) ∗
          ghostVar (rcOf K n g gs alb rg.dn).dur.st (1 : Qp).half (X.D, X.A.staged) ∗
          ghostVar (rcOf K n g gs alb rg.dn).dur.sv (1 : Qp).half (X.s, X.tp, (none : Option DiscPend)) ∗
          monoNatAuthOwn (rcOf K n g gs alb rg.dn).dur.lo 1 X.lo) ∗
      monoNatAuthOwn (rcOf K n g gs alb rg.dn).dur.comp (1 : Qp).half X.c ∗
      monoNatAuthOwn (rcOf K n g gs alb rg.dn).dur.lat 1 (latIdxD X.lat) ∗
      (⌜imgHolds v ⟨A, S⟩⌝ ∨
        ∃ op : DiskOp, winOf (logWin (K.γs n) (rcW K n rg.dn) (sidJ j)) (stWin (K.γs n) (rcW K n rg.dn) (sidJ j)) op ∗
          ⌜imgHolds v (op.apply ⟨A, S⟩)⌝) ⊢ |={⊤}=>
      ∃ X1 : SrvDur, deadCore (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) X1 ∗ ⌜X1.lat = X.lat ∧ rstRaft v X1⌝ := by
  subst hA hS
  iintro ⟨#HI, #HIF, Hd, Hca, Hla, Hw⟩
  icases Hw with (%hi | ⟨%op, Hw, %hi⟩)
  · imodintro
    iexists X
    isplitl [Hd]
    · icases Hd with (Hd | ⟨Hd, -, -, -, -⟩)
      · iapply srvDead_deadCore; iexact Hd
      · iexact Hd
    ipureintro; exact ⟨rfl, rstOk_raft v X.A X.D X hi rfl rfl rfl⟩
  · icases Hd with (Hd | ⟨Hd, Hpw, Hst, Hsv, Hloa⟩)
    · iapply dead_winfire K j n rg g gs alb X op v hi
      iframe HI HIF Hd Hca Hla Hw
    · iapply dead_winfire_inst K j n rg g gs alb X op v hi
      iframe Hd Hpw Hst Hsv Hloa Hca Hla Hw

/-- **The armed phase's crash, outside `rgInv`**: raft's crash state taken out (`raft_crash_snap`), the stores'
crashes at its store views, a surviving window fired. -/
theorem armed_out [ReceiptBoundLe GF (2 ^ 62)] (K : HCluster GF) (j n : Nat) (rg : RG) (g : DiskGen) (gs : SnapGen)
    (alb : GName) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino)
    (hwf : Fs.TreeWf rg.R V'.now) (ht : takenAt rg.J nN0 Dl V') :
    Inv (K.γs n) ∗ imgFree (K.γs n) (nroot .@ "hraftimg") (sidJ j) ∗ srvDurInvRaw (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) ∗ srvCrashTok (rcOf K n g gs alb rg.dn) ∗
      crashed (hC := hG.goose_localGS.goose_crashGS) ∗ £ 3 ∗ rgDisk K j n rg g ∗ rgSnaps K j n rg gs ∗
      DurFs.durInv (L := hG.goose_localGS) rg.dr (fRaft rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.dr ∗
      DurFs.durInv (L := hG.goose_localGS) rg.ds (fSnap rg.J) ∗ DurFs.durCrashTok (GF := GF) rg.ds ∗
      Fs.osSharedInv (L := hG.goose_localGS) rg.R ∗ Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) Dl false V' ∗ armedP rg ∗ token rg.γF ∗ token rg.γFs ⊢
      |={⊤}=> ∃ (vr vs : Option GoString) (D : List Fs.Ino), storesOut L' rg.J V' vr vs D ∗
        ∃ (X : SrvDur) (svs : List github_com.hashicorp.raft.Server),
          deadCoreH (K.γs n) (sidJ j) (rcOf K n g gs alb rg.dn) X svs ∗ ⌜rstOk vr vs X svs⌝ := by
  iintro ⟨#HI, #HIF, #Hdi, Hct, #Hcr, Hlc, Hdk, Hsn, #Hdir, Hdcr, #Hdis, Hdcs, #Hsh, Hrest, #Ha, HF, HFs⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ Hlc with ⟨Hl1, Hl⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hl with ⟨Hl2, Hl3⟩
  have hc := raft_crash_snap (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) (E := ⊤) (fun _ _ => CoPset.mem_full)
  have eL : ∀ A, (rcOf K n g gs alb rg.dn).ownL A = diskOwnL g A := fun _ => rfl
  have eS : ∀ S, (rcOf K n g gs alb rg.dn).ownS S = diskOwnS g S := fun _ => rfl
  have eSS : ∀ l, (rcOf K n g gs alb rg.dn).ownSS l = snapsOwn gs l := fun _ => rfl
  simp only [eL, eS, eSS] at hc
  imod hc $$ Hcr Hct Hdi Hl1 with ⟨%X, Hdead, HL, HS, HSS, Hcomp, Hlat, Hpend⟩
  imod rg_disk_armed K j n rg g L' V' Dl nN0 hwf ht (by decide) (by decide) X.A X.D
    $$ [Hdk Hl2 Hdcr HL HS Hrest HF] with ⟨⟨%vr, %D1, %hD1, Hfr, Htr, Hrest, Hw⟩, -⟩
  · iframe Hdk Hcr Hl2 Hdir Hdcr Hsh HL HS Hrest Ha HF
  imod rg_snaps_armed K j n rg gs L' V' (D1 ++ Dl) nRaftN0 hwf hD1 (by decide) (by decide) X.lat
    $$ [Hsn Hl3 Hdcs HSS Hrest HFs] with ⟨⟨%vs, %D2, %hD2, Hfs, Hts, Hrest, Hws⟩, -⟩
  · iframe Hsn Hcr Hl3 Hdis Hdcs Hsh HSS Hrest HFs
  -- the snapshot store's image: committed, or a close fired first (`dead_snapfire`); then the log and stable store's
  icases Hws with (⟨%svs, %hs, #Hl⟩ | ⟨%m, %b, Hq, %hb, %svs, %hs, #Hl⟩)
  · imod disk_out K j n rg g gs alb X X.A X.D vr rfl rfl $$ [Hdead Hcomp Hlat Hw] with ⟨%X1, Hc1, %hX1⟩
    · iframe HI HIF Hcomp Hlat Hw; ileft; iexact Hdead
    obtain ⟨hl1, hr1⟩ := hX1
    imod (deadCore_recPrefix (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) (E := ⊤) (fun _ _ => CoPset.mem_full) X1 rfl)
      $$ [HI Hc1] with ⟨Hc1, %hrp⟩
    · iframe HI Hc1
    imodintro
    iexists vr, vs, D2 ++ (D1 ++ Dl)
    unfold storesOut
    iframe Hfr Htr Hfs Hts Hrest
    iexists X1, svs
    isplitl [Hc1]
    · iapply (deadCore_toH (K.γs n) (sidJ j) (rcOf K n g gs alb rg.dn) X1 svs rfl hrp); iframe Hc1; rw [hl1]; iexact Hl
    ipureintro; exact ⟨hr1, by rw [hl1]; exact hs⟩
  · unfold rgQc
    icases Hq with ⟨-, HW⟩
    ihave HW := snapWin_rcOf K n g gs alb rg.dn (sidJ j) m b $$ HW
    imod (dead_snapfire (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) (E := ⊤) (fun _ _ => CoPset.mem_full) X m b hb)
      $$ [Hdead Hcomp Hlat Hpend HW] with ⟨%X', Hcase, Hcomp, Hlat, -, %hX'⟩
    · iframe HI Hdead Hcomp Hlat Hpend HW
    obtain ⟨hl', -, hA', hD', -⟩ := hX'
    imod disk_out K j n rg g gs alb X' X.A X.D vr hA' hD' $$ [Hcase Hcomp Hlat Hw] with ⟨%X1, Hc1, %hX1⟩
    · iframe HI HIF Hcomp Hlat Hw
      icases Hcase with (⟨Hd, -⟩ | Hd)
      · ileft; iexact Hd
      · iright; iexact Hd
    obtain ⟨hl1, hr1⟩ := hX1
    imod (deadCore_recPrefix (K.γs n) (rcOf K n g gs alb rg.dn) (sidJ j) (E := ⊤) (fun _ _ => CoPset.mem_full) X1 rfl)
      $$ [HI Hc1] with ⟨Hc1, %hrp⟩
    · iframe HI Hc1
    imodintro
    iexists vr, vs, D2 ++ (D1 ++ Dl)
    unfold storesOut
    iframe Hfr Htr Hfs Hts Hrest
    iexists X1, svs
    isplitl [Hc1]
    · iapply (deadCore_toH (K.γs n) (sidJ j) (rcOf K n g gs alb rg.dn) X1 svs rfl hrp); iframe Hc1; rw [hl1, hl']; iexact Hl
    ipureintro; exact ⟨hr1, by rw [hl1, hl']; exact hs⟩

/-- The restart's snapshot file holds the dead state's latest (with its servers), from the view's. -/
theorem rst_snap_fact (v : Option GoString) (lat lat' : SnapLatest) (svs svs' : List github_com.hashicorp.raft.Server) :
    latSrvs (GF := GF) lat' svs' ∗ latEquiv lat lat' svs ⊢ ⌜snapHolds v lat' svs' → snapHolds v lat svs⌝ := by
  iintro ⟨#Hl, #He⟩
  ihave %hq := latEquiv_pure lat lat' svs $$ He
  rcases lat' with _ | ⟨m', b'⟩
  · ipureintro
    intro h
    obtain ⟨S, hS, hv, hm⟩ := h
    rcases hq with ⟨h1, -⟩ | ⟨m, b, m', -, h2, -⟩
    · subst h1
      exact ⟨S, hS, hv, by rcases hl : S.latest with _ | _ <;> rw [hl] at hm <;> exact hm⟩
    · cases h2
  · rcases lat with _ | ⟨m, b⟩
    · unfold latEquiv; iexfalso; iexact He
    · unfold latEquiv latSrvs
      icases He with ⟨-, #Hs⟩
      ihave %he := ownSlice_agree _ _ _ _ _ $$ Hl Hs
      subst he
      ipureintro
      exact snapHolds_equiv v _ _ svs' hq

/-! ## The crash wand -/

theorem rgCr_tok (rg : RG) : rgCr (GF := GF) rg ∗ token rg.γk ⊢ False := by
  unfold rgCr
  iintro ⟨⟨-, H1⟩, H2⟩
  iapply token_exclusive $$ H1 H2

/-- **The crash of a generation** (see the file header and `BootDefs.lean`): the wand's later credit opens `rgInv`;
the marker's crash lemma, and the files whose `durSt` the phase keeps outside its crash disjunct, inside it; the
phase's crashed side closes it (the generation's token); the stores' crashes outside it (their banked credits);
the next generation's durable phase from the phase's, and its file system (`rgen_assemble`). -/
theorem rg_crash [ReceiptBoundLe GF (2 ^ 62)] (K : HCluster GF) (j : Nat) (rg : RG) (L' : GooseLocalGS GF) (V' : Fs.Hist) :
    rgKeep K j rg ∗ srvShareP K j ∗ £ 1 ∗ crashed (hC := hG.goose_localGS.goose_crashGS) ∗
      Fs.crashRest (fun _ _ => True) (Fs.gooseOsGS (L := hG.goose_localGS)) (Fs.gooseOsGS (L := nextL L')) [] false V' ∗ Fs.osInv (L := nextL L') ⊢
      |={⊤}=> rsrvGen (hG := ⟨hG.goose_globalGS, nextL L'⟩) K j := by
  have mD : (↑DurFs.durN : CoPset) ⊆ ⊤ \ ↑rgN := ndot_sub_top_diff "durable" "hraftrgen" (by decide)
  have mO : (↑Fs.osShN : CoPset) ⊆ ⊤ \ ↑rgN := ndot_sub_top_diff "osfsShared" "hraftrgen" (by decide)
  iintro ⟨Hk, #Hsp, Hlc, #Hcr, Hrest, #Hos'⟩
  unfold rgKeep
  icases Hk with ⟨#Hinv, Htk, #Hdir, Hdcr, #Hdis, Hdcs, #Hdin, Hdcn, #Hsh, %hRr⟩
  obtain ⟨hR, hr⟩ := hRr
  imod Fs.crashRest_treeWf (fun _ _ => True) hG.goose_localGS (nextL L') [] false V' rg.R ⊤
    (fun _ _ => CoPset.mem_full) $$ Hsh Hrest with ⟨%hwf, Hrest⟩
  unfold rgInv
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hb, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hb with Hb
  icases Hb with ⟨%sn, %ph, Hdsn, Hph, Hres⟩
  -- the marker, inside `rgInv`
  imod DurFs.durInv_crash (fun _ _ => True) hG.goose_localGS (nextL L') rg.dn0 (fN0 rg.J) rg.R [] false V' sn
    (⊤ \ ↑rgN) mD mO (fun i hi => by cases hi) $$ Hdin Hcr Hdcn Hdsn Hsh Hrest
    with ⟨%vn, %Dn, %hn, Hdsn, Hfn, Htn, Hrest⟩
  obtain ⟨hvn, hDn⟩ := hn
  have ht0 : takenAt rg.J nN0 (Dn ++ []) V' := takenAt_add (fN0 rg.J) rg.J [] [] Dn V' rfl (takenAt_nil _ _) hDn
  cases ph with
  | pre =>
    iunfold phRes at Hres
    icases Hres with ⟨%sr, %ss, Hdsr, Hdss, %hal, Hres⟩
    icases Hres with (Hlive | Hcr')
    rotate_left
    · iexfalso; iapply rgCr_tok rg; iframe Hcr' Htk
    imod DurFs.durInv_crash (fun _ _ => True) hG.goose_localGS (nextL L') rg.dr (fRaft rg.J) rg.R (Dn ++ []) false V' sr
      (⊤ \ ↑rgN) mD mO (hD_of (fRaft rg.J) rg.J nN0 _ V' rfl hwf ht0 (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide) (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide))
      $$ Hdir Hcr Hdcr Hdsr Hsh Hrest with ⟨%vr, %D1, %h1, Hdsr, Hfr, Htr, Hrest⟩
    have ht1 : takenAt rg.J nRaftN0 (D1 ++ (Dn ++ [])) V' :=
      takenAt_add (fRaft rg.J) rg.J nN0 _ D1 V' rfl ht0 h1.2
    imod DurFs.durInv_crash (fun _ _ => True) hG.goose_localGS (nextL L') rg.ds (fSnap rg.J) rg.R _ false V' ss
      (⊤ \ ↑rgN) mD mO (hD_of (fSnap rg.J) rg.J nRaftN0 _ V' rfl hwf ht1 (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide) (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide))
      $$ Hdis Hcr Hdcs Hdss Hsh Hrest with ⟨%vs, %D2, %h2, Hdss, Hfs, Hts, Hrest⟩
    imod Hclose $$ [Hdsn Hph Hdsr Hdss Htk] with -
    · inext; iexists sn, RPh.pre; iframe Hdsn Hph; iunfold phRes; iexists sr, ss; iframe Hdsr Hdss
      isplitl []; · ipureintro; exact hal
      iright; iunfold rgCr; iframe Hcr Htk
    iapply rgen_assemble K j rg.R rg.J L' V' _ vr vs vn hR hr
    iframe Hsp Hsh Hrest Hos'
    isplitl [Hfr Htr Hfs Hts Hfn Htn]
    · unfold nextFiles; iframe Hfr Htr Hfs Hts Hfn Htn
    rw [cur_of_alt_none hal.1 h1.1, cur_of_alt_none hal.2 h2.1]
    unfold rsrvDur
    icases Hlive with (⟨%hu, HU⟩ | ⟨%n, %hm, HM⟩)
    · ileft; iframe HU; ipureintro; exact n0_unmarked hu hvn
    · iright; iexists n; iframe HM; ipureintro; exact n0_marked hm hvn
  | unm =>
    iunfold phRes at Hres
    icases Hres with ⟨%sr, %ss, Hdsr, Hdss, %hal, Hres⟩
    icases Hres with (⟨%hu, HU⟩ | Hcr')
    rotate_left
    · iexfalso; iapply rgCr_tok rg; iframe Hcr' Htk
    imod DurFs.durInv_crash (fun _ _ => True) hG.goose_localGS (nextL L') rg.dr (fRaft rg.J) rg.R (Dn ++ []) false V' sr
      (⊤ \ ↑rgN) mD mO (hD_of (fRaft rg.J) rg.J nN0 _ V' rfl hwf ht0 (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide) (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide))
      $$ Hdir Hcr Hdcr Hdsr Hsh Hrest with ⟨%vr, %D1, %h1, Hdsr, Hfr, Htr, Hrest⟩
    have ht1 : takenAt rg.J nRaftN0 (D1 ++ (Dn ++ [])) V' :=
      takenAt_add (fRaft rg.J) rg.J nN0 _ D1 V' rfl ht0 h1.2
    imod DurFs.durInv_crash (fun _ _ => True) hG.goose_localGS (nextL L') rg.ds (fSnap rg.J) rg.R _ false V' ss
      (⊤ \ ↑rgN) mD mO (hD_of (fSnap rg.J) rg.J nRaftN0 _ V' rfl hwf ht1 (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide) (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide))
      $$ Hdis Hcr Hdcs Hdss Hsh Hrest with ⟨%vs, %D2, %h2, Hdss, Hfs, Hts, Hrest⟩
    imod Hclose $$ [Hdsn Hph Hdsr Hdss Htk] with -
    · inext; iexists sn, RPh.unm; iframe Hdsn Hph; iunfold phRes; iexists sr, ss; iframe Hdsr Hdss
      isplitl []; · ipureintro; exact hal
      iright; iunfold rgCr; iframe Hcr Htk
    iapply rgen_assemble K j rg.R rg.J L' V' _ vr vs vn hR hr
    iframe Hsp Hsh Hrest Hos'
    isplitl [Hfr Htr Hfs Hts Hfn Htn]
    · unfold nextFiles; iframe Hfr Htr Hfs Hts Hfn Htn
    unfold rsrvDur
    ileft; iframe HU; ipureintro; exact n0_unmarked hu hvn
  | fresh n g gs =>
    iunfold phRes at Hres
    icases Hres with (⟨%hf, #Hch, Hpkg, Hdk, Hsn, Hl2⟩ | Hcr')
    rotate_left
    · iexfalso; iapply rgCr_tok rg; iframe Hcr' Htk
    imod Hclose $$ [Hdsn Hph Htk] with -
    · inext; iexists sn, RPh.fresh n g gs; iframe Hdsn Hph; iunfold phRes; iright; iunfold rgCr; iframe Hcr Htk
    icases (lc_split (n := 1) (m := 1)).1 $$ Hl2 with ⟨Hl1, Hl1'⟩
    imod rg_disk_nv K j n rg g L' V' _ nN0 hwf ht0 (by decide) (by decide) $$ [Hdk Hl1 Hdcr Hrest]
      with ⟨%vr, %D1, %h1, Hfr, Htr, Hrest⟩
    · iframe Hdk Hcr Hl1 Hdir Hdcr Hsh Hrest
    imod rg_snaps_nv K j n rg gs L' V' _ nRaftN0 hwf h1 (by decide) (by decide) $$ [Hsn Hl1' Hdcs Hrest]
      with ⟨%vs, %D2, %h2, Hfs, Hts, Hrest⟩
    · iframe Hsn Hcr Hl1' Hdis Hdcs Hsh Hrest
    iapply rgen_assemble K j rg.R rg.J L' V' _ vr vs vn hR hr
    iframe Hsp Hsh Hrest Hos'
    isplitl [Hfr Htr Hfs Hts Hfn Htn]
    · unfold nextFiles; iframe Hfr Htr Hfs Hts Hfn Htn
    unfold rsrvDur rsrvU
    ileft
    isplitl []; · ipureintro; exact n0_unmarked hf.1 hvn
    iright; iexists n; iframe Hch Hpkg; ipureintro; exact hf.2
  | mark n g gs =>
    iunfold phRes at Hres
    icases Hres with (⟨%hf, #Hch, Hpkg, Hdk, Hsn, Hl2, ⟨%sst, %hsst, HA, HS⟩, HSS, Hb, HF, HFs⟩ | Hcr')
    rotate_left
    · iexfalso; iapply rgCr_tok rg; iframe Hcr' Htk
    imod Hclose $$ [Hdsn Hph Htk] with -
    · inext; iexists sn, RPh.mark n g gs; iframe Hdsn Hph; iunfold phRes; iright; iunfold rgCr; iframe Hcr Htk
    icases (lc_split (n := 1) (m := 1)).1 $$ Hl2 with ⟨Hl1, Hl1'⟩
    imod rg_disk_b1 K j n rg g L' V' _ nN0 hwf ht0 (by decide) (by decide) _ sst $$ [Hdk Hl1 Hdcr HA HS Hrest Hb HF]
      with ⟨⟨%vr, %D1, %h1, Hfr, Htr, Hrest, %hi⟩, Hb, -⟩
    · iframe Hdk Hcr Hl1 Hdir Hdcr Hsh HA HS Hrest Hb HF
    imod rg_snaps_b1 K j n rg gs L' V' _ nRaftN0 hwf h1 (by decide) (by decide) none
      $$ [Hsn Hl1' Hdcs HSS Hrest Hb HFs] with ⟨⟨%vs, %D2, %h2, Hfs, Hts, Hrest, %svs, %hs, -⟩, -, -⟩
    · iframe Hsn Hcr Hl1' Hdis Hdcs Hsh HSS Hrest Hb HFs
    iapply rgen_assemble K j rg.R rg.J L' V' _ vr vs vn hR hr
    iframe Hsp Hsh Hrest Hos'
    isplitl [Hfr Htr Hfs Hts Hfn Htn]
    · unfold nextFiles; iframe Hfr Htr Hfs Hts Hfn Htn
    unfold rsrvDur
    rcases n0_marking hf.1 hvn with hm | hu
    · iright; iexists n
      isplitl []; · ipureintro; exact hm
      unfold rsrvM srvPkg
      icases Hpkg with ⟨#HI, Hbun, #Hfr', #Hls⟩
      ihave ⟨#Hsv, #Hii, Hdc⟩ := bundle_deadCore (K.γs n) (sidJ j) (rcW K n rg.dn) sst hsst $$ Hbun
      iframe Hch
      isplitl []; · ipureintro; exact hf.2
      isplitl []; · unfold srvPkgP; iframe HI Hsv Hfr' Hls Hii
      iexists (rcW K n rg.dn), (freshDur (K.γs n).cv (K.γs n).g (sidJ j) sst), svs
      isplitl [Hdc]
      · iapply (deadCore_toH (K.γs n) (sidJ j) (rcW K n rg.dn) _ svs rfl (recPre_none _ rfl)); iframe Hdc
        unfold latSrvs freshDur; itrivial
      ipureintro; exact ⟨rfl, rstOk_raft vr _ sst _ hi rfl rfl rfl, hs⟩
    · ileft
      isplitl []; · ipureintro; exact hu
      unfold rsrvU; iright; iexists n; iframe Hch Hpkg; ipureintro; exact hf.2
  | marked n g gs =>
    iunfold phRes at Hres
    icases Hres with (⟨%hf, #Hch, Hpkg, Hdk, Hsn, Hl2, ⟨%sst, %hsst, HA, HS⟩, HSS, Hb, HF, HFs⟩ | Hcr')
    rotate_left
    · iexfalso; iapply rgCr_tok rg; iframe Hcr' Htk
    imod Hclose $$ [Hdsn Hph Htk] with -
    · inext; iexists sn, RPh.marked n g gs; iframe Hdsn Hph; iunfold phRes; iright; iunfold rgCr; iframe Hcr Htk
    icases (lc_split (n := 1) (m := 1)).1 $$ Hl2 with ⟨Hl1, Hl1'⟩
    imod rg_disk_b1 K j n rg g L' V' _ nN0 hwf ht0 (by decide) (by decide) _ sst $$ [Hdk Hl1 Hdcr HA HS Hrest Hb HF]
      with ⟨⟨%vr, %D1, %h1, Hfr, Htr, Hrest, %hi⟩, Hb, -⟩
    · iframe Hdk Hcr Hl1 Hdir Hdcr Hsh HA HS Hrest Hb HF
    imod rg_snaps_b1 K j n rg gs L' V' _ nRaftN0 hwf h1 (by decide) (by decide) none
      $$ [Hsn Hl1' Hdcs HSS Hrest Hb HFs] with ⟨⟨%vs, %D2, %h2, Hfs, Hts, Hrest, %svs, %hs, -⟩, -, -⟩
    · iframe Hsn Hcr Hl1' Hdis Hdcs Hsh HSS Hrest Hb HFs
    iapply rgen_assemble K j rg.R rg.J L' V' _ vr vs vn hR hr
    iframe Hsp Hsh Hrest Hos'
    isplitl [Hfr Htr Hfs Hts Hfn Htn]
    · unfold nextFiles; iframe Hfr Htr Hfs Hts Hfn Htn
    unfold rsrvDur
    iright; iexists n
    isplitl []; · ipureintro; exact n0_marked hf.1 hvn
    unfold rsrvM srvPkg
    icases Hpkg with ⟨#HI, Hbun, #Hfr', #Hls⟩
    ihave ⟨#Hsv, #Hii, Hdc⟩ := bundle_deadCore (K.γs n) (sidJ j) (rcW K n rg.dn) sst hsst $$ Hbun
    iframe Hch
    isplitl []; · ipureintro; exact hf.2
    isplitl []; · unfold srvPkgP; iframe HI Hsv Hfr' Hls Hii
    iexists (rcW K n rg.dn), (freshDur (K.γs n).cv (K.γs n).g (sidJ j) sst), svs
    isplitl [Hdc]
    · iapply (deadCore_toH (K.γs n) (sidJ j) (rcW K n rg.dn) _ svs rfl (recPre_none _ rfl)); iframe Hdc
      unfold latSrvs freshDur; itrivial
    ipureintro; exact ⟨rfl, rstOk_raft vr _ sst _ hi rfl rfl rfl, hs⟩
  | rstd n g v =>
    iunfold phRes at Hres
    icases Hres with ⟨Hdss, Hres⟩
    icases Hres with (⟨%hm, Hdk, Hl1, %hN, #Hch, #HpP, ⟨%rc, %X, %svs, %A, %S, Hdh, HA, HS, %hfx⟩, Hb, HF, HFs⟩ |
      Hcr')
    rotate_left
    · iexfalso; iapply rgCr_tok rg; iframe Hcr' Htk
    imod DurFs.durInv_crash (fun _ _ => True) hG.goose_localGS (nextL L') rg.ds (fSnap rg.J) rg.R (Dn ++ []) false V'
      ⟨v, none⟩ (⊤ \ ↑rgN) mD mO (hD_of (fSnap rg.J) rg.J nN0 _ V' rfl hwf ht0 (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide) (by simp only [fRaft, fSnap, DurFs.DFile.tb]; decide))
      $$ Hdis Hcr Hdcs Hdss Hsh Hrest with ⟨%vs, %D2, %h2, Hdss, Hfs, Hts, Hrest⟩
    have ht1 : takenAt rg.J nSnapN0 (D2 ++ (Dn ++ [])) V' :=
      takenAt_add (fSnap rg.J) rg.J nN0 _ D2 V' rfl ht0 h2.2
    imod Hclose $$ [Hdsn Hph Hdss Htk] with -
    · inext; iexists sn, RPh.rstd n g v; iframe Hdsn Hph; iunfold phRes; isplitl [Hdss]; · iexact Hdss
      iright; iunfold rgCr
      iframe Hcr Htk
    imod rg_disk_b1 K j n rg g L' V' _ nSnapN0 hwf ht1 (by decide) (by decide) A S $$ [Hdk Hl1 Hdcr HA HS Hrest Hb HF]
      with ⟨⟨%vr, %D1, %h1, Hfr, Htr, Hrest, %hi⟩, -, -⟩
    · iframe Hdk Hcr Hl1 Hdir Hdcr Hsh HA HS Hrest Hb HF
    iapply rgen_assemble K j rg.R rg.J L' V' _ vr vs vn hR hr
    iframe Hsp Hsh Hrest Hos'
    isplitl [Hfr Htr Hfs Hts Hfn Htn]
    · unfold nextFiles; iframe Hfr Htr Hfs Hts Hfn Htn
    obtain ⟨hsh, hsnap, hAm, hAci, -, hS, -⟩ := hfx
    have hvs : vs = v := cur_of_alt_none (s := ⟨v, none⟩) rfl h2.1
    unfold rsrvDur
    iright; iexists n
    isplitl []; · ipureintro; exact n0_marked hm hvn
    unfold rsrvM
    iframe Hch HpP
    isplitl []; · ipureintro; exact hN
    iexists rc, X, svs
    iframe Hdh
    ipureintro; exact ⟨hsnap, rstOk_raft vr A S X hi hAm hAci hS, by rw [hvs]; exact hsh⟩
  | rst n g gs =>
    iunfold phRes at Hres
    icases Hres with (⟨%hm, Hdk, Hsn, Hl2, %hN, #Hch, #HpP,
      ⟨%rc, %X, %svs, %A, %S, %lat', Hdh, HA, HS, HSS, #He, %hfx⟩, Hb, HF, HFs⟩ | Hcr')
    rotate_left
    · iexfalso; iapply rgCr_tok rg; iframe Hcr' Htk
    imod Hclose $$ [Hdsn Hph Htk] with -
    · inext; iexists sn, RPh.rst n g gs; iframe Hdsn Hph; iunfold phRes; iright; iunfold rgCr; iframe Hcr Htk
    icases (lc_split (n := 1) (m := 1)).1 $$ Hl2 with ⟨Hl1, Hl1'⟩
    imod rg_disk_b1 K j n rg g L' V' _ nN0 hwf ht0 (by decide) (by decide) A S $$ [Hdk Hl1 Hdcr HA HS Hrest Hb HF]
      with ⟨⟨%vr, %D1, %h1, Hfr, Htr, Hrest, %hi⟩, Hb, -⟩
    · iframe Hdk Hcr Hl1 Hdir Hdcr Hsh HA HS Hrest Hb HF
    imod rg_snaps_b1 K j n rg gs L' V' _ nRaftN0 hwf h1 (by decide) (by decide) lat'
      $$ [Hsn Hl1' Hdcs HSS Hrest Hb HFs] with ⟨⟨%vs, %D2, %h2, Hfs, Hts, Hrest, %svs', %hs, #Hl⟩, -, -⟩
    · iframe Hsn Hcr Hl1' Hdis Hdcs Hsh HSS Hrest Hb HFs
    ihave %hsf := rst_snap_fact vs X.lat lat' svs svs' $$ [Hl He]
    · iframe Hl He
    iapply rgen_assemble K j rg.R rg.J L' V' _ vr vs vn hR hr
    iframe Hsp Hsh Hrest Hos'
    isplitl [Hfr Htr Hfs Hts Hfn Htn]
    · unfold nextFiles; iframe Hfr Htr Hfs Hts Hfn Htn
    obtain ⟨hsnap, hAm, hAci, -, hS, -⟩ := hfx
    unfold rsrvDur
    iright; iexists n
    isplitl []; · ipureintro; exact n0_marked hm hvn
    unfold rsrvM
    iframe Hch HpP
    isplitl []; · ipureintro; exact hN
    iexists rc, X, svs
    iframe Hdh
    ipureintro; exact ⟨hsnap, rstOk_raft vr A S X hi hAm hAci hS, hsf hs⟩
  | armed n g gs alb =>
    iunfold phRes at Hres
    icases Hres with (⟨%hf, Hdk, Hsn, Hl3, #Hch, #HpP, #Hdi, Hct, #Ha, HF, HFs⟩ | Hcr')
    rotate_left
    · iexfalso; iapply rgCr_tok rg; iframe Hcr' Htk
    imod Hclose $$ [Hdsn Hph Htk] with -
    · inext; iexists sn, RPh.armed n g gs alb; iframe Hdsn Hph; iunfold phRes; iright; iunfold rgCr
      iframe Hcr Htk
    iunfold srvPkgP at HpP
    icases HpP with ⟨#HI, #Hsv, #Hfr', #Hls, #Hii⟩
    ihave #HIF := imgFree_inv (K.γs n) (sidJ j) $$ Hii
    imod armed_out K j n rg g gs alb L' V' _ hwf ht0 $$ [Hct Hl3 Hdk Hsn Hdcr Hdcs Hrest HF HFs]
      with ⟨%vr, %vs, %D, Hout, %X, %svs, Hdh, %hrs⟩
    · iframe HI HIF Hdi Hct Hcr Hl3 Hdk Hsn Hdir Hdcr Hdis Hdcs Hsh Hrest Ha HF HFs
    unfold storesOut
    icases Hout with ⟨Hfr, Htr, Hfs, Hts, Hrest⟩
    iapply rgen_assemble K j rg.R rg.J L' V' _ vr vs vn hR hr
    iframe Hsp Hsh Hrest Hos'
    isplitl [Hfr Htr Hfs Hts Hfn Htn]
    · unfold nextFiles; iframe Hfr Htr Hfs Hts Hfn Htn
    unfold rsrvDur
    iright; iexists n
    isplitl []; · ipureintro; exact n0_marked hf.1 hvn
    unfold rsrvM
    iframe Hch
    isplitl []; · ipureintro; exact hf.2
    isplitl []; · unfold srvPkgP; iframe HI Hsv Hfr' Hls Hii
    iexists (rcOf K n g gs alb rg.dn), X, svs
    iframe Hdh
    ipureintro; exact ⟨rfl, hrs⟩

end crash'

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
