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

end arms

end Perennial.EtcdGrove.etcd_dist.Skel
