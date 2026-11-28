/-
(hraft_robust R6) **The crash wand's lemmas on raft's dead crash state** (`rg_crash`'s pieces):
* `bundle_deadCore`: the genesis state's dead crash state (a first start's crash after the bootstrap: `mark`);
* `dead_compact`: a compaction (`logWin`'s second disjunct, `DeleteRange(mn, mx)` with the frontier, latest and
  durable bounds of `mx`) that survived keeps the dead crash state valid over the image with the prefix deleted
  (`lo` raised to `mx + 1`), with `raft_crash_auth`'s authorities.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Vacant
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.Crash
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SnapCrash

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
    srvBundle γ i ⊢ isSrv γ i ∗ deadCore γ rc i (freshDur γ.cv γ.g i sst) := by
  iintro Hb
  ihave ⟨#Hs, Hv⟩ := fresh_vacant γ i
    { rc with ownL := fun _ => iprop(True), ownS := fun _ => iprop(True), ownSS := fun _ => iprop(True) } sst hsst
    $$ [Hb]
  · iframe Hb
    isplitl []; · itrivial
    isplitl []; · itrivial
    itrivial
  iframe Hs
  iunfold srvVacant at Hv
  icases Hv with ⟨Ho, Hdv, Hlc, Htc, Hcc, -, -, -, %Hp, -, Htp, Hdp⟩
  obtain ⟨hlo, hlc, hvm, htd, hci, -, -, hrest⟩ := Hp
  unfold deadCore
  iframe Ho Hdv Hlc Htc Hcc Htp Hdp
  isplitl []
  · ipureintro; exact ⟨hlo, hlc, hvm, htd, hci, hrest⟩
  unfold latestDur latestOk freshDur
  dsimp only
  isplitl []; · itrivial
  ileft; ipureintro; rfl

/-- **A surviving compaction** (see the file header). -/
theorem dead_compact (rc : RCtx GF) (X : SrvDur) (mn mx : Nat) (hi' : w64) :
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
  obtain ⟨⟨hlo1, hlo2⟩, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩⟩ := Hp
  iexists { X with A := X.A.delete mn mx hi', lo := Max.max X.lo (mx + 1) }
  dsimp only
  iframe Ho Hdv Hlc Htc Hcc Hlat Htp Hdp
  ipureintro
  refine ⟨⟨⟨fun k e hk => ?_, fun k hk1 hk2 => ?_⟩, by omega, hvm, htd, hci,
    ⟨⟨fun d hd => ?_, hpd, by omega⟩, hcd, hq5a, hq5b⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [LogAbs.delete_m, crash_lookup_del] at hk
    split at hk
    · cases hk
    · exact hlo1 k e hk
  · rw [LogAbs.delete_m, crash_lookup_del, if_neg (by omega)]
    exact hlo2 k (by omega) hk2
  · have := hdl d hd; have := hcd d hd; omega

/-! ## The next generation's file system -/

/-- What the three files' crash lemmas leave at the next generation's names (`L''`), their contents. -/
def nextFiles (L'' : GooseLocalGS GF) (J : Fs.Ino) (V' : Fs.Hist) (vr vs vn : Option GoString) : IProp GF :=
  iprop(DurFs.durFound (L := L'') (fRaft J) V'.now vr ∗ DurFs.durFoundTmp (L := L'') (fRaft J) V'.now ∗
    DurFs.durFound (L := L'') (fSnap J) V'.now vs ∗ DurFs.durFoundTmp (L := L'') (fSnap J) V'.now ∗
    DurFs.durFound (L := L'') (fN0 J) V'.now vn ∗ DurFs.durFoundTmp (L := L'') (fN0 J) V'.now)

/-- The durable phase names no local ghost state: the same at the next generation's heap. -/
theorem rsrvDur_gen (L' : GooseLocalGS GF) (K : HK GF) (j : Nat) (vr vs vn : Option GoString) :
    rsrvDur K j vr vs vn ⊢ rsrvDur (hG := ⟨hG.goose_globalGS, nextL L'⟩) K j vr vs vn := by
  with_unfolding_all exact .rfl

set_option maxHeartbeats 1000000 in
theorem srvShareP_gen (L' : GooseLocalGS GF) (K : HK GF) (j : Nat) :
    srvShareP K j ⊢ srvShareP (hG := ⟨hG.goose_globalGS, nextL L'⟩) K j := by
  with_unfolding_all exact .rfl

/-- **The next generation from the crash's files**: the crashed tree's shared view (`crashRest_treeWf`,
`crashRest_treeS`), split at the data directory. -/
theorem rgen_assemble (K : HK GF) (j : Nat) (R : Fs.Roots) (J : Fs.Ino) (L' : GooseLocalGS GF) (V' : Fs.Hist)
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

/-! ## The phases' window families, refuted or taken -/

instance armedP_persistent (rg : RG) : Persistent (armedP (GF := GF) rg) := by
  unfold armedP; infer_instance

theorem rgWin_refute (K : HK GF) (j n : Nat) (rg : RG) (op : DiskOp) :
    winOf (rgWl K j n rg) (rgWs K j n rg) op ∗ dghostVar rg.γb (DFrac.own 1) (1 : Nat) ⊢ False := by
  cases op <;> unfold winOf rgWl rgWs armedP bootLend <;> iintro ⟨(⟨Ha, -⟩ | Hl), Hb⟩
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Ha Hb; exact absurd h (by decide)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hl Hb; exact absurd h (by decide)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Ha Hb; exact absurd h (by decide)
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hl Hb; exact absurd h (by decide)

theorem rgQc_refute (K : HK GF) (j n : Nat) (rg : RG) (m : SnapshotMeta) (b : List w8) :
    rgQc K j n rg m b ∗ dghostVar rg.γb (DFrac.own 1) (1 : Nat) ⊢ False := by
  unfold rgQc armedP
  iintro ⟨⟨Ha, -⟩, Hb⟩
  ihave %h := dghostVar_agree _ _ _ _ _ $$ Ha Hb; exact absurd h (by decide)

theorem rgWl_armed (K : HK GF) (j n : Nat) (rg : RG) (op : LogOp) :
    rgWl K j n rg op ∗ armedP rg ⊢ logWin (K.γs n) (rcW K n rg.dn) (sidJ j) op := by
  unfold rgWl armedP bootLend
  iintro ⟨(⟨-, H⟩ | Hl), Ha⟩
  · iexact H
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hl Ha; exact absurd h (by decide)

theorem rgWs_armed (K : HK GF) (j n : Nat) (rg : RG) (op : StableOp) :
    rgWs K j n rg op ∗ armedP rg ⊢ stWin (K.γs n) (rcW K n rg.dn) (sidJ j) op := by
  unfold rgWs armedP bootLend
  iintro ⟨(⟨-, H⟩ | Hl), Ha⟩
  · iexact H
  · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hl Ha; exact absurd h (by decide)

/-! ## The stores' crashes, at the generation's names -/

/-- **`dir/raft`'s crash, with the views, the bootstrap done** (`γb` at `1`: the windows refuted; `Wf` held). -/
theorem rg_disk_b1 (K : HK GF) (j n : Nat) (rg : RG) (g : DiskGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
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
theorem rg_disk_nv (K : HK GF) (j n : Nat) (rg : RG) (g : DiskGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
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
theorem rg_disk_armed (K : HK GF) (j n : Nat) (rg : RG) (g : DiskGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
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
theorem rg_snaps_b1 (K : HK GF) (j n : Nat) (rg : RG) (gs : SnapGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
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
theorem rg_snaps_nv (K : HK GF) (j n : Nat) (rg : RG) (gs : SnapGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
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
theorem rg_snaps_armed (K : HK GF) (j n : Nat) (rg : RG) (gs : SnapGen) (L' : GooseLocalGS GF) (V' : Fs.Hist) (Dl : List Fs.Ino) (bs : List GoString)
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

end crash'

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
