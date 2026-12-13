/- I-S, I-F. A snapshot rename can overlap the old backend's commit.
Use a single crash outcome to recover the database and the snapshot directory. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornCrash

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

section arms
open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 4000000

/-- I-S, I-F. Crash the running commit, both rename claims, and the
snapshot directory together. A missing taken image is excused only
when it became the new database. Every other removal still has its
original live receipt. -/
theorem bornRunRen_directory (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dc : List Ino)
    (V' : Hist) (c : DataNU) (R : Roots) (k : w64) (js i0 is : Ino) (xr : Nat) (er : Fs.LogEntry)
    (img : w64 → backend.Data → IProp GF) (Ds : backend.Data) (dq : DFrac)
    (γb : BNames) (P : BParams) (W Pk : IProp GF)
    (KB IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γt : GName)
    (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (d : DA) (u : Nat) (hu : u < uint.nat k) (hr : d.ren = some (uint.nat k))
    (hs : d.snaps.lookup (uint.nat k) = some Ds)
    (Js : List Ino) (jd jm : Ino) (img' : w64 → backend.Data → IProp GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (hg : gnAtB g γf)
    (hrd : (c.dd, jd) ∈ R)
    (hfs : ∃ cx, theFs GF = some cx) (hV2 : V'.2 = []) (hw : TreeWf R V'.now)
    (hjm : V'.now.entry jd go!"member" = some (.dir jm))
    (htd : touchP (V'.now.entry jd)) (htm : touchP (V'.now.entry jm))
    (hJs : ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hD : ∀ i ∈ Dc, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let d0 := fun Dl : backend.Data =>
      { d with snaps := snapsKeep (fun j => min u (uint.nat (metaIdx Dl)) < j) d.snaps };
    ⊢ osSharedInv (L := atCtxD L) R -∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dc true V' -∗
      bornRenSrc c L (uint.nat k) js is xr er -∗ Robust.dataRenName js i0 is xr er -∗
      osPathS (L := atCtxD L) R (config.snapDirOf c.dd) dq js -∗ □ img k Ds -∗
      bbolt.fileHoldsMDurC is Ds -∗ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      cmtInvKc γb P W Pk i0 KB IC Out gic gout γt Hk Pr -∗ token γt -∗
      osSharedInv (L := atCtxD L') R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      Robust.dataSnapOwnJ L' (c.toN R) -∗ osSpineDur jd [go!"member", go!"snap"] js -∗
      £ 1 -∗ snapDirKeep (config.snapDirOf c.dd) c.γsd img (rmTB γf WLb) -∗
      takeRowB g γf WLb (some k) -∗ □ (∀ i D, img i D -∗ img' i D) ={⊤}=∗
      ∃ (Dr : List Ino) (Dl Dn : backend.Data) (ko : Option (w64 × backend.Data)) (idb : Ino)
          (D' : backend.Data) (d' : DA) (M : GMap w64 backend.Data) (E : GMap w64 Unit),
        KB Dl Dn ∗ ⌜V'.now.entry js go!"db" = some (.file idb)⌝ ∗
        ⌜Skel.Model.dataAbsCrash skelP (dataAOf (daCur (d0 Dl) Dl Dn)) (dataAOf d') ∧
          d'.db = some D' ∧
          ((ko = some (k, Ds) ∧ idb = i0 ∧ (D' = Dl ∨ D' = Dn) ∧ d' = daRest (d0 Dl) Dl D') ∨
           (ko = none ∧ idb = is ∧ D' = Ds ∧ d' = daRestRen (d0 Dl) (uint.nat k) Ds))⌝ ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) idb D' ∗
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R (config.snapDirOf c.dd) c.γsd img'
          (fun i => iprop(rmLiveB γf WLb i ∨ ⌜ko = none ∧ i = k⌝)) M E ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js ∗
        osSpineDur (hG := ⟨G, atCtxD L'⟩) jm [go!"snap"] js ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member"] jm ∗
        osNames (L := atCtxD L') jd (.except [go!"member"]) (DFrac.own 1) (namesOf V' jd (.except [go!"member"])) ∗
        touchLeft (hG := ⟨G, atCtxD L'⟩) (namesOf V' jd (.except [go!"member"])) ∗
        osNames (L := atCtxD L') jm (.except [go!"snap"]) (DFrac.own 1) (namesOf V' jm (.except [go!"snap"])) ∗
        touchLeft (hG := ⟨G, atCtxD L'⟩) (namesOf V' jm (.except [go!"snap"])) ∗
        Robust.dataSnapCall L' (c.toN R) ∗
        osNames (L := atCtxD L') js (.only [go!"db"]) (DFrac.own 1) (namesOf V' js (.only [go!"db"])) ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (Dr ++ Dc) true V' := by
  classical
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro d0
  iintro #Hsi Hr Hsrc Hdb Hp #Hi Hs Hlc #Hcr Hci Htk #Hsi' HJs Hown #Hsp Hlc2 Hkeep Htr #Himg
  imod bornRunRen_crash Q L L' Dc V' c R k js i0 is xr er img Ds dq γb P W Pk KB IC Out
      gic gout γt Hk Pr hQ nec d u hu hr hs $$ Hsi Hr Hsrc Hdb Hp Hi Hs Hlc Hcr Hci Htk
      with ⟨Hr, %Dl, %Dn, %ko, %idb, HK, %hdbV, Hkit, Hfile⟩
  let rem := fun i : w64 => iprop(rmLiveB (GF := GF) γf WLb i ∨ ⌜snapCrash.kidx ko ≠ some k ∧ i = k⌝)
  have h3 := dataIdleU_crash3G Q L L' Dc true V' Js (c.toN R) jd jm js
      iprop(emp)
      iprop(∃ (D' : backend.Data) (d' : DA),
            ⌜Skel.Model.dataAbsCrash skelP (dataAOf (daCur (d0 Dl) Dl Dn)) (dataAOf d') ∧
              d'.db = some D' ∧
              ((ko = some (k, Ds) ∧ idb = i0 ∧ (D' = Dl ∨ D' = Dn) ∧ d' = daRest (d0 Dl) Dl D') ∨
               (ko = none ∧ idb = is ∧ D' = Ds ∧ d' = daRestRen (d0 Dl) (uint.nat k) Ds))⌝ ∗
            bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) idb D')
      iprop(∃ (M : GMap w64 backend.Data) (E : GMap w64 Unit),
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R (config.snapDirOf c.dd) c.γsd img' rem M E)
      hrd hfs hV2 hw hjm htd htm hJs hsd hfit hD
  simp only [DataNU.toN_R, DataNU.toN_dd] at h3
  imod h3 $$ Hr Hsi Hsi' HJs Hown Hsp [] [Hfile] [Hlc2 Hkeep Htr Hkit]
    with ⟨%Dr, ⟨%M, %E, Hraw⟩, ⟨%D', %d', %hres, Hf⟩, #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iempintro
  · iintro %Dx %hDx Hr -
    have hiD : idb ∉ Dx := fun hm => hDx idb hm _ hdbV
    imod Hfile $$ %Dx %hiD Hr with ⟨%D2, %d2, %hD2, Hf, Hr⟩
    imodintro
    iexists [idb]
    simp only [List.singleton_append]
    iframe Hr
    isplitr
    · ipureintro
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun i => file_ne_of_ne hw hdbV (.inr (Robust.snapDBName_ne_db i).symm),
          file_ne_of_ne hw hdbV (.inr (by decide))⟩
      · exact ⟨fun i => hDx x h _, hDx x h _⟩
    iexists D2, d2
    iframe Hf
    ipureintro; exact hD2
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    imod snapCrash.snapDir_crashRawMK (nec := nec) Q (atCtxD L) (atCtxD L') Dx true V' hV2 R js
        (config.snapDirOf c.dd) c.γsd img img' (rmTB γf WLb) rem ko hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hlc2 Hkeep Hcr [Htr] Himg Hk Hsi Hr Hdo Hslots Hkit with ⟨%D4, %M0, %M, %E, -, Hraw, Hr⟩
    · iintro %S #HS
      ihave #Haway := takeRowB_rmW g γf WLb (some k) (some (k, Ds)) hg rfl $$ Htr %S HS
      iintro !> %i %hi
      by_cases he : i = k
      · subst i; iright; ipureintro; exact ⟨hi.2, rfl⟩
      ileft
      iapply Haway $$ %i
      ipureintro
      exact ⟨hi.1, fun h => he (Option.some.inj h).symm⟩
    imodintro
    iexists D4
    iframe Hr
    iexists M, E
    iexact Hraw
  imodintro
  iexists Dr, Dl, Dn, ko, idb, D', d', M, E
  iframe HK Hf Hsp' Hsm' Hsdm' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hr
  isplitr; · ipureintro; exact hdbV
  isplitr; · ipureintro; exact hres
  iapply snapCrash.snapDirRawM_monoRm (hG := ⟨G, atCtxD L'⟩) R (config.snapDirOf c.dd) c.γsd img' rem _ M E $$ [] Hraw
  iintro !> %i H
  icases H with (H | ⟨%hne, %he⟩)
  · ileft; iexact H
  iright; ipureintro
  rcases hres.2.2 with h | h
  · exact absurd (by rw [h.1]; rfl) hne
  exact ⟨h.1, he⟩

/-- I-S, I-W. Resolve the directory's one possible exception using the
first WAL notification and the installed file's index. Recovered held
images must be present, including the one restored on a lost rename.
Read the old floor without advancing it. -/
theorem bornRunRen_rest (L : GooseLocalGS GF) (R : Roots) (c : DataNU) (γf : GName)
    (WLb : Nat → IProp GF) (w w' : Robust.WalAbs)
    (hc : Skel.Model.walAbsCrashG (walOf w) (walOf w'))
    (img : w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (M : GMap w64 backend.Data) (E : GMap w64 Unit) (d d' : DA) (Dl Dn D' Ds : backend.Data)
    (k : w64) (ko : Option (w64 × backend.Data)) (u f : Nat)
    (hfu : f ≤ u) (hfl : f ≤ uint.nat (metaIdx Dl))
    (hln : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)) (hu : u < uint.nat k)
    (hi : uint.nat (metaIdx Ds) = uint.nat k)
    (hout : let d0 := {d with snaps := snapsKeep (fun j => min u (uint.nat (metaIdx Dl)) < j) d.snaps};
            (ko = some (k, Ds) ∧ (D' = Dl ∨ D' = Dn) ∧ d' = daRest d0 Dl D') ∨
            (ko = none ∧ d' = daRestRen d0 (uint.nat k) Ds)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ WLb (uint.nat k) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (∀ (j : Nat) (D : backend.Data), ⌜d.snaps !! j = some D⌝ →
          ∃ (i : w64) (V : backend.Data), ⌜uint.nat i = j ∧ ∀ D0, eqD D0 V → eqD D0 D⌝ ∗
            snapSaved c.γsd i ∗ □ img i V) -∗
      □ (∀ (i : w64) (D1 D2 : backend.Data), img i D1 -∗ img i D2 -∗ ⌜eqD D1 D2⌝) -∗
      monoNatAuthOwn γf 1 f -∗
      snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd img
        (fun i => iprop(rmLiveB γf WLb i ∨ ⌜ko = none ∧ i = k⌝)) M E -∗
      monoNatAuthOwn γf 1 f ∗ snapCrash.snapDirRawM R (config.snapDirOf c.dd) c.γsd img (rmLawW w' d') M E ∗
      ⌜∀ (j : Nat) (D : backend.Data), d'.snaps !! j = some D →
        ∃ (i : w64) (V : backend.Data), uint.nat i = j ∧ E !! i ≠ none ∧ M !! i = some V ∧ eqD V D⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsub : ∀ j D, d'.snaps !! j = some D →
      f < j ∧ d.snaps !! j = some D ∧ (ko = none → j ≠ uint.nat k) := by
    intro j D hj
    rcases hout with ⟨hko, -, rfl⟩ | ⟨-, rfl⟩
    · simp only [daRest] at hj
      obtain ⟨hp, ho⟩ := snapsKeep_some hj
      exact ⟨by omega, ho, fun h => by simp [hko] at h⟩
    · simp only [daRestRen] at hj
      obtain ⟨hne, hkeep⟩ := (GMap.lookup_delete_Some _ _ _ _).1 hj
      obtain ⟨hp, ho⟩ := snapsKeep_some hkeep
      exact ⟨by omega, ho, fun _ => by omega⟩
  have hdb : ∀ D, d'.db = some D →
      f ≤ uint.nat (metaIdx D) ∧ (ko = none → uint.nat k ≤ uint.nat (metaIdx D)) := by
    intro D hD
    rcases hout with ⟨hko, h, rfl⟩ | ⟨-, rfl⟩
    · simp only [daRest, Option.some.injEq] at hD
      subst D
      refine ⟨?_, fun h => by simp [hko] at h⟩
      rcases h with rfl | rfl <;> omega
    · simp only [daRestRen, Option.some.injEq] at hD
      subst D; exact ⟨by omega, fun _ => by omega⟩
  let rem := fun i : w64 => iprop(rmLiveB (GF := GF) γf WLb i ∨ ⌜ko = none ∧ i = k⌝)
  iintro #Hk #Hwal #Hsv #Hdet Ha Hraw
  icases snapCrash.snapDirRawM_savedAll_dom R (config.snapDirOf c.dd) c.γsd img rem M E
      (monoNatAuthOwn γf 1 f) (fun j => d'.snaps !! j) eqD $$ [] Hdet [] Ha Hraw
      with ⟨Hraw, Ha, %hdom⟩
  · iintro !> %j %D %hj
    iapply Hsv $$ %j %D %((hsub j D hj).2.1)
  · iintro !> %i %hi' Ha Hrm
    obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.mp hi'
    obtain ⟨hlt, -, hne⟩ := hsub _ D hD
    icases Hrm with (Hrm | ⟨%hko, %he⟩)
    · ihave %hle := rmLiveB_floor γf WLb f i $$ Ha Hrm
      omega
    exact absurd (congrArg uint.nat he) (hne hko)
  icases snapCrash.snapDirRawM_monoRmF R (config.snapDirOf c.dd) c.γsd img rem (rmLawW w' d') M E
      (monoNatAuthOwn γf 1 f) $$ [] Ha Hraw with ⟨Ha, Hraw⟩
  · iintro !> %i Ha Hrm
    icases Hrm with (Hrm | ⟨%hko, %he⟩)
    · ihave %hle := rmLiveB_floor γf WLb f i $$ Ha Hrm
      iframe Ha
      iapply (rmLawW_of_liveF WLb hc f d' (fun D hD => (hdb D hD).1)) $$ Hwal %i
      iapply rmLiveB_to_liveF γf WLb f i $$ [$Hrm]
      ipureintro; exact hle
    subst i
    iframe Ha
    iapply (rmLawW_of_liveF WLb hc (uint.nat k) d' (fun D hD => (hdb D hD).2 hko)) $$ Hwal %k
    iunfold rmLiveF
    have hpos : rmAt k = uint.nat k := by unfold rmAt; omega
    rw [hpos]
    iframe Hk; ipureintro; exact Nat.le_refl _
  iframe Ha Hraw
  ipureintro; exact hdom

open Perennial.EtcdGrove.Skel.Model (Img MOk)

/-- I-S, I-B, I-W. Recover the running store during a live install. Both
the provenance and the restored snapshots follow the physical rename.
Return the original floor and receipt authority for retirement. -/
theorem bornRunRen_recover (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF)
    (V' : Hist) (c : DataNU) (R R0 : Roots) (k : w64) (jd jm js i0 is : Ino)
    (hd hm : NamesH) (xr : Nat) (er : Fs.LogEntry) (Ds : backend.Data)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γb : BNames) (P : BParams) (W Pk : IProp GF)
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γt : GName)
    (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (d : DA) (u : Nat) (hu : u < uint.nat k) (hr : d.ren = some (uint.nat k))
    (hs : d.snaps.lookup (uint.nat k) = some Ds) (hi : uint.nat (metaIdx Ds) = uint.nat k)
    (γf γc : GName) (g : DataGB) (SD WLb : Nat → IProp GF) (hg : gnAtB g γf)
    (hrd : (c.dd, jd) ∈ R0) (hown : lvlOwnP jd hd go!"member" true)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hSD : ∀ j, SD j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (C : List LogEntry) (A A2 : List Nat) (w w' : Robust.WalAbs)
    (hM : MOk (P := skelP) C (dataAOf d) A) (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗
      □ (∀ (i : w64) (D1 D2 : backend.Data), img L' i D1 -∗ img L' i D2 -∗ ⌜eqD D1 D2⌝) -∗
      (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) -∗ skelClb c.γ.cl C -∗
      (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ □ WLb (uint.nat k) -∗
      floorCeilB γf γc u -∗ recRowB g.γrc γf WLb d -∗ takeRowB g γf WLb (some k) -∗
      □ (∀ D0 : backend.Data, ⌜d.db = some D0⌝ → monoNatLbOwn γf (uint.nat (metaIdx D0))) -∗
      □ (∀ (j : Nat) (D' : backend.Data), ⌜d.snaps !! j = some D'⌝ →
        ∃ (i : w64) (V : backend.Data), ⌜uint.nat i = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗
          snapSaved c.γsd i ∗ □ img L i V) -∗
      linkCopy L jd go!"member" (some go!"snap") (jm, hm) -∗
      osSpineDur jm [go!"snap"] js -∗ osSpineDur jd [go!"member", go!"snap"] js -∗
      osNames (L := atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd -∗
      osNames (L := atCtxD L) jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm -∗
      bornRenSrc c L (uint.nat k) js is xr er -∗ Robust.dataRenName js i0 is xr er -∗
      osPathS (L := atCtxD L) R0 (config.snapDirOf c.dd) DFrac.discard js -∗ □ img L k Ds -∗
      dbCertS c.γ (some (uint.nat k)) Ds -∗ bbolt.fileHoldsMDurC is Ds -∗
      £ 1 -∗ cmtInvKc γb P W Pk i0 (kbStageB c γc g.γb d.prov) IC Out gic gout γt Hk Pr -∗ token γt -∗
      £ 1 -∗ snapDirKeep (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) -∗
      dataRootU c L R0 -∗ idPfxInv c.gen c.pfx -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) -∗
      crashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List LogEntry) (f : Nat), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ MOk (P := skelP) C' (dataAOf dcur) (A ++ A2) ∧
          Skel.Model.dataAbsCrash skelP (dataAOf dcur) (dataAOf d') ∧
          dcur.ren = d.ren ∧ dcur.prov = d.prov ∧ walSyncedIn (walOf w') ∧
          ∃ D, d'.db = some D ∧ f ≤ uint.nat (metaIdx D) ∧
            ∀ j, d.snaps !! j ≠ none → j ≤ uint.nat (metaIdx D) ∨ d'.snaps !! j ≠ none⌝ ∗
        monoNatAuthOwn γf 1 f ∗ recRowB g.γrc γf WLb d ∗ RestDBw c img eqD w' L' d' := by
  classical
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩

  iintro #Himg #Hdet #Hwlw #Hgd #Hc0 #HSD #Hw Hfr Hrow Htr #Hlb0 #Hsv Hcpy #Hsm #Hsp Hcd Hcm
    Hsrc Hren Hpath #Hik #Hcs Hfs Hlc Hci Htk Hlc2 Hkeep Hroot #Hid Hin Hic #Hcr
  iunfold dataRootU at Hroot
  icases Hroot with ⟨-, -, #Hsi0, -⟩
  iunfold dataInU at Hin
  icases Hin with ⟨%Dc, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos, #Hab, Hpath', HJs⟩
  imod osSharedInv_roots (L := atCtxD L) R0 ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) R0 R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) R0 (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm', h1, h2'⟩ := memberCrash.walk_two hwk
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"snap"] jm js
    $$ Hsi Hr Hsm with ⟨%hwm, Hr⟩
  have ejm : jm' = jm := (hw.2.2.2.2 _ _ _ _ _ h2' (walk_one hwm)).1
  have h1m : V'.now.entry jd go!"member" = some (.dir jm) := ejm ▸ h1
  have hkc : callKey R0 (config.snapDirOf c.dd) = callKey R0 c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : Robust.dataSnapOwnJ L' (c.toN R0) $$ [Hcp]
  · iunfold Robust.dataSnapOwnJ; iframe Hos; simp only [DataNU.toN_R, DataNU.toN_dd]; rw [hkc]; iexact Hcp
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  obtain ⟨ssd, hn0⟩ := hown
  isimp only [linkCopy] at Hcpy
  icases Hcpy with ⟨%hlk, %hlf, #Hlk⟩
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own (1 : Qp).half),
      ((jd, NameSet.only [go!"member"], hlk), DFrac.discard)] $$ [Hcd Hcm]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitr; · iexact Hlk
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.valAfter jd K go!".touch" :=
    hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember
  have eM : V'.now.entry jm go!".touch" = hm.valAfter jm K go!".touch" :=
    hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap
  have htd : touchP (V'.now.entry jd) := by
    simp only [touchP]; rw [eD]; exact (ssd K).2
  -- The discarded member link and both probes were read at the same cut.
  have hfm : lvlFactK jm hm go!"snap" K := hlf _ _ rfl rfl K trivial (by
    rw [← hK3 (jd, NameSet.only [go!"member"], hlk) (by simp) _ (by simp [NameSet.Mem])]; exact h1m)
  have htm : touchP (V'.now.entry jm) := by
    simp only [touchP]; rw [eM]; exact hfm.2.1
  have hnms : (∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      (∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"]) :=
    ⟨namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb))) (hn0 K),
     namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb))) hfm.2.2⟩

  imod bornRunRen_directory Q L L' Dc V' c R0 k js i0 is xr er (img L) Ds DFrac.discard γb P W Pk
      (kbStageB c γc g.γb d.prov) IC Out gic gout γt Hk Pr hQ nec d u hu hr hs Js jd jm (img L')
      γf g WLb hg hrd hfs hV2 hw h1m htd htm (hJs jd hrd) hsd hfit (hD jd hrd)
      $$ Hsi Hr Hsrc Hren Hpath Hik Hfs Hlc Hcr Hci Htk Hsi' HJs Hown Hsp Hlc2 Hkeep Htr Himg
      with ⟨%Dr, %Dl, %Dn, %ko, %idb, %D', %d', %M, %E, HK, %hdbV, ⟨%hac, %hdb', %hout⟩, Hf', Hraw,
        #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, -⟩
  -- Read the ceiling and cap at the same floor used to check old receipts.
  iunfold floorCeilB at Hfr
  icases Hfr with ⟨%f, Ha, #Hcap, %hfu⟩
  iunfold kbStageB at HK
  icases HK with ⟨%n, Hbit, HK, -, HcapA⟩
  ihave %hfl0 := monoNatLbOwn_valid γc 1 (uint.nat (metaIdx Dl)) f $$ HcapA Hcap
  have hfl := hfl0.2
  ihave %hn := bootBit_noRecord g.γb _ n w' $$ [Hbit]
  · iframe Hbit Hgd
  ihave HK := dsKBP_mono c.γ hn d.prov Dl Dn $$ HK
  iunfold dsKBP at HK
  icases HK with ⟨%C1, #Hc1, %hI, #HcL, -, #Hcn⟩
  ihave %h0all := floor_lb_all γf f d $$ Ha Hlb0
  icases born_records L c.γsd g.γrc γf WLb d A2 SD f (gnAtB_rcAtF hg) hSD $$ HSD Ha Hrow
      with ⟨Ha, Hrow, %h2⟩
  have hcmp : ⊢ skelClb (GF := GF) c.γ.cl C -∗ skelClb c.γ.cl C1 -∗ ⌜C <+: C1 ∨ C1 <+: C⌝ :=
    skelK_Clb_cmp (GF := GF) c.γ.cl C C1
  ihave %hc := hcmp $$ Hc0 Hc1
  obtain ⟨C', hCe, hC', hIl, hIn⟩ : ∃ C', (C' = C1 ∨ C' = C) ∧ C <+: C' ∧
      Img skelP C' (dataOf Dl) ∧ Img skelP C' (dataOf Dn) := by
    rcases hc with h | h
    · exact ⟨C1, .inl rfl, h, hI.1, hI.2.1⟩
    · exact ⟨C, .inr rfl, List.prefix_refl C, Skel.Model.Img_prefix h hI.1, Skel.Model.Img_prefix h hI.2.1⟩
  let d0 : DA := {d with snaps := snapsKeep (fun j => min u (uint.nat (metaIdx Dl)) < j) d.snaps}
  have hcur : MOk (P := skelP) C' (dataAOf (daCur d0 Dl Dn)) (A ++ A2) := by
    obtain ⟨D0, hdb⟩ : ∃ D0, d.db = some D0 := by
      have := hM.2.2.1
      cases h : d.db with
      | none => simp [h] at this
      | some D0 => exact ⟨D0, rfl⟩
    have h0 := h0all D0 hdb
    refine MOk_bornKeepK d (by intro j; omega) hM hfl ?_ hdb hC' hIl hIn (by omega) hI.2.2 h2
    intro j hj
    rw [hr] at hj
    cases hj
    exact ⟨by omega, by intro i hit; omega⟩
  -- Even when the rename was lost, its first notification rules out an empty WAL.
  ihave %hwk' := Hwlw $$ %(uint.nat k) Hw
  have hsy := walSyncedIn_of_pos_crash (hwk'.2 (by omega)) hcG
  have hnr : ¬ noRecord w' := fun h => not_walSyncedIn_of_nil h hsy
  have hresult : (ko = some (k, Ds) ∧ (D' = Dl ∨ D' = Dn) ∧ d' = daRest d0 Dl D') ∨
      (ko = none ∧ d' = daRestRen d0 (uint.nat k) Ds) := by
    rcases hout with h | h
    · exact .inl ⟨h.1, h.2.2⟩
    exact .inr ⟨h.1, h.2.2.2⟩
  icases bornRunRen_rest L' R0 c γf WLb w w' hcG (img L') eqD M E d d' Dl Dn D' Ds k ko u f
      hfu hfl hI.2.2 hu hi hresult $$ Hw Hwlw [] Hdet Ha Hraw with ⟨Ha, Hraw', %hsn⟩
  · iintro !> %j %D %hj
    icases Hsv $$ %j %D %hj with ⟨%i, %V, %hV, #Hs, #Hi⟩
    iexists i, V
    isplitr; · ipureintro; exact hV
    isplitr
    · iapply (show snapSaved (hG := ⟨G, atCtxD L⟩) c.γsd i ⊢ snapSaved (hG := ⟨G, atCtxD L'⟩) c.γsd i from by
        unfold snapSaved; exact .rfl) $$ Hs
    iintro !>; iapply Himg $$ Hi
  ihave #Hdc : dbCertP (hG := ⟨G, atCtxD L'⟩) c.γ (noRecord w') d'.prov D' $$ []
  · iapply dbCertP_gen G L L' c.γ (noRecord w') d'.prov D'
    rcases hout with ⟨-, -, hD', rfl⟩ | ⟨-, -, rfl, rfl⟩
    · by_cases he : D' = Dl
      · subst D'
        simp [daRest]
        iexact HcL
      obtain rfl := hD'.resolve_left he
      ihave #Hneq := Hcn $$ %he
      simp [daRest, he]
      iexact Hneq
    · simp only [daRestRen]
      iapply (dbCertP_false c.γ hnr _ _).2 $$ Hcs
  have hpr : d'.pend = none ∧ d'.ren = none := by
    rcases hresult with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have hret : f ≤ uint.nat (metaIdx D') ∧
      ∀ j, d.snaps !! j ≠ none → j ≤ uint.nat (metaIdx D') ∨ d'.snaps !! j ≠ none := by
    have hlo : f ≤ uint.nat (metaIdx D') ∧ min u (uint.nat (metaIdx Dl)) ≤ uint.nat (metaIdx D') := by
      have := hI.2.2
      rcases hout with ⟨-, -, hD', -⟩ | ⟨-, -, rfl, -⟩
      · rcases hD' with rfl | rfl <;> omega
      omega
    refine ⟨hlo.1, ?_⟩
    intro j hj
    by_cases hle : j ≤ uint.nat (metaIdx D')
    · exact .inl hle
    right
    have hkeep : d0.snaps !! j ≠ none := by
      simp [d0, snapsKeep_lookup, (show min u (uint.nat (metaIdx Dl)) < j by omega)]
      exact hj
    rcases hout with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · exact hkeep
    simp only [daRestRen]
    rw [GMap.lookup_delete_ne _ (by omega)]
    exact hkeep
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  ihave Hroot := dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath' [Hsp']
  · iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd
  icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
  icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
  imodintro
  iexists daCur d0 Dl Dn, d', C', f
  iframe Ha Hrow
  isplitr
  · rcases hCe with rfl | rfl
    · iexact Hc1
    · iexact Hc0
  isplitr; · ipureintro; exact ⟨hC', hcur, hac, rfl, rfl, hsy, D', hdb', hret⟩
  iapply restDBRP_w c img eqD w' L' _
  iunfold RestDBRP
  isplitr; · ipureintro; exact hpr
  iframe Hid'
  iexists R0, jd, jm, js, idb, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
    namesOf V' js (.only [go!"db"]), D', M, E
  isplitr
  · ipureintro
    refine ⟨hrd, probeSettled_namesOf V' hV2 jd _ ht1, probeSettled_namesOf V' hV2 jm _ ht2, namesOf_nil_settled V' hV2 js _,
      dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, hdb', ?_, hsn⟩
    rw [memberCrash.namesOf_only_cur]; exact hdbV
  iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hdc Hraw' Hroot

end arms

end Perennial.EtcdGrove.etcd_dist.Skel
