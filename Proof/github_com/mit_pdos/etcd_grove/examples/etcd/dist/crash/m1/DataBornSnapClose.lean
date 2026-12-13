/- Lean-first (no Rocq counterpart).

**The snapshot directory's `mkdir` window closed on the born store** (Data/K1 lead 32; I-F, I-B, I-S; ledger "the snap
link window", "the pending link's facts hold at the crashes the level's own facts hold"). After `bootstrapSnapshot`'s
first start made `member/snap` at `js` (`bootstrapSnapshot.specAt`'s `.lent` post: the member directory's `snap` link
claim back at `hm'` naming `js`, committed below `n`, and code's half of the new directory's claim, naming nothing but
possibly `.touch`, every non-`.touch` writer below `n`), the store's rest arm goes from the snap window
(`K = some (true, some (js, hs))`, no snapshot row) to the snapshot row `os = some (js, hs.restrict js (.only [db]))`:

* the link claim (the store's pending half and code's two quarters) is the durable link `osSpineDur jm [snap] js`
  (half discarded, `nameCrash` at `n`) and a quarter the new directory's path;
* the new directory's claim (the store's half and code's) is carved (`carveFreeR`, `snapDir_carveRaw`) into the claim
  on `db` (the row's `rmWinRow … none`), every index's name free and the rest of the directory's names (`dirR`): the raw
  directory at the empty maps (`snapCrash.snapDirRawM_emptyI`, with the row's snapshot map authority at `∅`);
* the member level's row becomes the durable one, its history restricted off `snap` (the data level's link copy re-made
  at it, `lvlFactK_restrict`), and the data level's kept quarter of the `member` link is released (`memberKq (some _)
  = none`);
* the member directory's call permission (code's, whole) is split: a half back to code at the root's key (for the
  snapshotter's handle, `snapHB`), a quarter the snapshot row's (`snapCallCB`), a quarter `dirR`'s.

No `FsNoErrAll` premise: the raw forms need no file-system invariant; the file system's configuration
(`∃ cx, theFs GF = some cx`, `dataStoreB`'s) gives the probe leftover's `onFs`.

Defs tier: lemmas; no proof of a Go function's `wp_proof`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSnapMk

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section carveR
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (I-F; Data/K1 lead 32) **The free names of an empty directory, raw** (`bootSnap.carveFree` into the raw form
`snapCrash.freeG emp (rootsIs R)`, no file-system invariant): one claim each, free in every crash keeping the entries
below the committed bound `n`. -/
theorem carveFreeR (R : Roots) (d : GoString) (j : Ino) (E : CoPset) (hE : ↑osShN ⊆ E) (n : Nat) :
    ∀ (l X : List GoString) (q qc : Qp) (h : NamesH), l.Nodup → (∀ b ∈ l, b ∉ X) →
    (∀ b ∈ l, NameOk b ∧ PathFits (child d b)) → (∀ b, h.cur !! b = none) →
    (∀ xe ∈ h.ents, ∀ b ∈ l, xe.2.1.op.Writes j b → xe.1 < n) →
    ⊢ osSharedInv (GF := GF) R -∗ osCommitLb n -∗ osPathS R d (DFrac.own q) j -∗
      osCallPerm (callKey R d) qc -∗ osNames j (.except X) (DFrac.own 1) h ={E}=∗
      ([∗list] b ∈ l, snapCrash.freeG iprop(emp) (snapCrash.rootsIs R) (child d b)) ∗
      ∃ (q' qc' : Qp) (h' : NamesH), osPathS R d (DFrac.own q') j ∗ osCallPerm (callKey R d) qc' ∗
        osNames j (.except (X ++ l)) (DFrac.own 1) h' ∗ ⌜∀ b, h'.cur !! b = none⌝ ∗
        ⌜∀ xe ∈ h'.ents, ∃ xe' ∈ h.ents, xe'.1 = xe.1 ∧ xe'.2.1 = xe.2.1⌝
  | [], X, q, qc, h, _, _, _, hcur, _ => by
    iintro #Hsh #Hlb Hp Hc Hn
    imodintro
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iexists q, qc, h
    rw [List.append_nil]
    iframe Hp Hc Hn
    isplitr
    · ipureintro; exact hcur
    ipureintro; exact fun xe hxe => ⟨xe, hxe, rfl, rfl⟩
  | b :: l, X, q, qc, h, hl, hX, hok, hcur, hn => by
    iintro #Hsh #Hlb Hp Hc Hn
    have hbX : b ∉ X := hX b (List.mem_cons_self ..)
    imod osNames_split R j (.except X) [b] h hE $$ Hsh Hn with ⟨Hb, Hr⟩
    have hb : (NameSet.except X).inter [b] = .only [b] := by
      simp only [NameSet.inter, List.filter_cons, List.filter_nil]
      simp [hbX]
    have hd : (NameSet.except X).diff [b] = .except (X ++ [b]) := rfl
    rw [hb, hd]
    imod osNames_histCoh R j (.only [b]) (DFrac.own 1) _ hE $$ Hsh Hb with ⟨Hb, %hcoh⟩
    rw [← Qp.half_add_half q, ← Qp.half_add_half qc]
    icases (osPathS_frac R d q.half q.half j).1 $$ Hp with ⟨Hp1, Hp2⟩
    icases (osCallPerm_split (callKey R d) qc.half qc.half).1 $$ Hc with ⟨Hc1, Hc2⟩
    have hl' := List.nodup_cons.1 hl
    imod carveFreeR R d j E hE n l (X ++ [b]) q.half qc.half (h.restrict j (.except (X ++ [b]))) hl'.2
      (fun c hc hm => by
        rcases List.mem_append.1 hm with h' | h'
        · exact hX c (List.mem_cons_of_mem _ hc) h'
        · rw [List.mem_singleton] at h'; subst h'; exact hl'.1 hc)
      (fun c hc => hok c (List.mem_cons_of_mem _ hc))
      (fun c => bootSnap.restrictN_none _ _ hcur c)
      (fun xe hxe c hc hw => by
        obtain ⟨xe', hxe', h1, h2, -⟩ := bootSnap.ents_of_restrict hxe
        rw [← h1]; exact hn xe' hxe' c (List.mem_cons_of_mem _ hc) (h2 ▸ hw))
      $$ Hsh Hlb Hp2 Hc2 Hr with ⟨Hl, %q'', %qc'', %h'', Hp'', Hc'', Hn'', %hc'', %he''⟩
    imodintro
    rw [show X ++ b :: l = X ++ [b] ++ l by simp]
    have he' : ∀ xe ∈ h''.ents, ∃ xe' ∈ h.ents, xe'.1 = xe.1 ∧ xe'.2.1 = xe.2.1 := by
      intro xe hxe
      obtain ⟨xe1, hxe1, h1, h2⟩ := he'' xe hxe
      obtain ⟨xe2, hxe2, h3, h4, -⟩ := bootSnap.ents_of_restrict hxe1
      exact ⟨xe2, hxe2, h3.trans h1, h4.trans h2⟩
    isplitl [Hl Hp1 Hc1 Hb]
    rotate_left
    · iexists q'', qc'', h''
      iframe Hp'' Hc'' Hn''
      ipureintro; exact ⟨hc'', he'⟩
    iapply BigSepL.bigSepL_cons.2
    iframe Hl
    unfold snapCrash.freeG snapCrash.rootsIs backend.nameCrash
    iexists R, d, b, DFrac.own q.half, j, qc.half, h.restrict j (.only [b])
    iframe Hp1 Hc1 Hb
    isplitr
    · ipureintro
      exact ⟨rfl, (hok b (List.mem_cons_self ..)).1, bootSnap.restrictN_none _ _ hcur b,
        (hok b (List.mem_cons_self ..)).2⟩
    isplitr; · ipureintro; rfl
    iexists n
    iframe Hlb
    ipureintro
    have hc := backend.crashLeaves_of_coh hcoh (b := b) (by simp [NameSet.Mem]) (n := n)
      (fun xe hxe => by
        obtain ⟨xe', hxe', h1, h2, c, hc, hw⟩ := bootSnap.ents_of_restrict hxe
        simp only [NameSet.Mem, List.mem_singleton] at hc
        subst hc
        rw [← h1]; exact hn xe' hxe' c (List.mem_cons_self ..) hw)
    exact backend.crashLeaves_mono hc (fun v hv => by rw [hv]; exact bootSnap.restrictN_none _ _ hcur b)

/-- (I-F, I-S; Data/K1 lead 32) **A new snapshot directory carved raw, its `db` claim kept**: as
`snapDir_carveDb`, into the raw form (`dirR`, the probe leftover, every index's name free; no `FsNoErrAll`): the claim
on `db` split off first and returned whole at its restricted history, the snapshot names free in every crash keeping
the entries below `n`, the rest of the directory's names `dirR`'s at `n`. -/
theorem snapDir_carveRaw (R : Roots) (dd : GoString) (J : Ino) (q qc : Qp) (h : NamesH) (n : Nat)
    (E : CoPset) (hE : ↑osShN ⊆ E) (hd : DirFits dd) (hfs : ∃ cx, theFs GF = some cx)
    (hcur : ∀ b, h.cur !! b = none)
    (hn : ∀ xe ∈ h.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes J b → xe.1 < n) :
    ⊢ osSharedInv (GF := GF) R -∗ osCommitLb n -∗
      osPathS R (config.snapDirOf dd) (DFrac.own q) J -∗
      osCallPerm (callKey R (config.snapDirOf dd)) qc -∗ osNames J (.except []) (DFrac.own 1) h ={E}=∗
      osNames J (.only [go!"db"]) (DFrac.own 1) (h.restrict J (.only [go!"db"])) ∗
      ∃ h' : NamesH, snapCrash.dirR R (config.snapDirOf dd) J h' ∗ snapTouchOwn h' ∗
        [∗list] i ∈ snap.allW64,
          snapCrash.freeG iprop(emp) (snapCrash.rootsIs R) (snap.snapDBPath (config.snapDirOf dd) i) := by
  iintro #Hsh #Hlb Hp Hc Hn
  imod Fs.osNames_splitAt R J go!"db" h hE $$ Hsh Hn with ⟨Hdb, Hr⟩
  have hnodup : (snap.allW64.map snap.snapDBName).Nodup := (List.nodup_cons.1 bootSnap.snapNames_nodup).2
  have hnotdb : ∀ b ∈ snap.allW64.map snap.snapDBName, b ∉ [go!"db"] := by
    intro b hb hm
    rw [List.mem_singleton] at hm
    subst hm
    exact (List.nodup_cons.1 bootSnap.snapNames_nodup).1 hb
  imod carveFreeR R (config.snapDirOf dd) J E hE n (snap.allW64.map snap.snapDBName)
    [go!"db"] q qc (h.restrict J (.except [go!"db"])) hnodup hnotdb
    (fun b hb => bootSnap.snapNames_ok hd b (List.mem_cons_of_mem _ hb))
    (fun b => bootSnap.restrictN_none _ _ hcur b)
    (fun xe hxe b hb hw => by
      obtain ⟨xe', hxe', h1, h2, -⟩ := bootSnap.ents_of_restrict hxe
      rw [← h1]
      exact hn xe' hxe' b (bootSnap.touch_not_snapName b (List.mem_cons_of_mem _ hb)) (h2 ▸ hw))
    $$ Hsh Hlb Hp Hc Hr with ⟨Hl, %q', %qc', %h', Hp', Hc', Hn', %hc', %he'⟩
  have hX : [go!"db"] ++ snap.allW64.map snap.snapDBName = snap.snapDirNames := rfl
  rw [hX]
  imod Fs.osNames_histCoh R J (.except snap.snapDirNames) (DFrac.own 1) h' hE $$ Hsh Hn'
    with ⟨Hn', %hcoh⟩
  have hnd : ∀ (b : GoString), (NameSet.except snap.snapDirNames).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h'.ents, xe.1 < n → K xe.1) → h'.valAfter J K b = none := by
    intro b hb ht K hK
    rw [bootSnap.valAfter_committed hcoh hb (fun xe hxe hw => by
      obtain ⟨xe', hxe', h1, h2⟩ := he' xe hxe
      obtain ⟨xe2, hxe2, h3, h4, -⟩ := bootSnap.ents_of_restrict hxe'
      rw [← h1, ← h3]; exact hn xe2 hxe2 b ht (h4 ▸ h2 ▸ hw)) K hK]
    exact hc' b
  rw [BigSepL.bigSepL_map]
  obtain ⟨cx, hcx⟩ := hfs
  imodintro
  iframe Hdb
  iexists h'
  isplitl [Hp' Hc' Hn']
  · iunfold snapCrash.dirR
    iexists q', qc', n
    iframe Hp' Hc' Hn' Hlb
    ipureintro
    refine ⟨fun b hb ht K hK J' e => ?_, fun b hb K hK hne => ?_⟩
    · rw [hnd b hb ht K hK] at e; cases e
    · by_cases ht : b = go!".touch"
      · subst ht; decide
      · exact absurd (hnd b hb ht K hK) hne
  isplitr
  · iunfold snapTouchOwn
    rw [backend.onFs_some hcx]
    ileft
    ipureintro
    intro i
    rw [hc' _]
    exact fun e => by cases e
  simp only [bootSnap.snapDBPath_child]
  iexact Hl

end carveR

section closeS
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-F, I-S; Data/K1 lead 32, ledger "the snap link window" item 6) **The snap window closed** (after
`bootstrapSnapshot`'s first start made `member/snap` at `js`; see the module docstring): against code's two quarters of
the member directory's `snap` link claim at `hm'` (naming `js`, every entry below the commit bound `n`), its quarter of
the member path, the member directory's whole call permission and its half of the new directory's claim at `hs` (the
window's value; naming nothing, its non-`.touch` writers below `n`), the rest arm goes to the snapshot row `os = some
(js, hs.restrict js (.only [db]))` with no window, and code gets half the root's call permission back. -/
theorem restCB_snapClose (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (o : Prop)
    (W : Ino × NamesH → Option NamesH → Prop) (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (γR γM : GName) (d : DA)
    (R' : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (jm js : Ino) (hs hm' : NamesH) (n : Nat)
    (hJ : hm'.cur !! go!"snap" = some (.dir js)) (hn : hm'.next ≤ n)
    (hwr : ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < n)
    (hcur : ∀ b, hs.cur !! b = none) {Em : CoPset} (hE : ↑osShN ⊆ Em) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ osSharedInv (L := atCtxD L) R' -∗ Robust.dataPin γR R' -∗ memberAtB c L γR jm -∗
      restCB c eqD o W Rm L γR γM d none (some (true, some (js, hs))) -∗
      osPathS (L := atCtxD L) R' (child c.dd go!"member") (DFrac.own (1 : Qp).half.half) jm -∗
      osCallPerm (L := atCtxD L) (callKey R' (child c.dd go!"member")) 1 -∗
      osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) hm' -∗
      osNames (L := atCtxD L) js (.except []) (DFrac.own (1 : Qp).half) hs -∗
      osCommitLb (L := atCtxD L) n ={Em}=∗
      restCB c eqD o W Rm L γR γM d ∗ osCallPerm (L := atCtxD L) (callKey R' c.dd) (1 : Qp).half := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hsi #HpR' #Hma H HpM Hcp Hq Hjs #Hlb
  iunfold restCB at H
  icases H with ⟨%hpr, %R, %jd, %hd, %om, %os, %M, %E, %hf, #HpR, #HpMp, Hl0, Hl1, Hos, Hroot⟩
  ihave %eR := dataPin_agreeB γR R' R $$ HpR' HpR
  subst eR
  obtain ⟨rfl, hom, -⟩ := hf.2.2.2.2.2.2 rfl
  rcases om with _ | ⟨jm', hm⟩
  · exact absurd rfl hom
  have hdb0 : d.db = none := by
    cases h0 : d.db with
    | none => rfl
    | some x => exact absurd rfl (hf.2.2.1 (.inl (by rw [h0]; exact Option.some_ne_none x)))
  -- the root's path: `jd`, clean
  iunfold dataRootCBw at Hroot
  icases Hroot with ⟨%jd0, Hp, -⟩
  rw [show lvlDq (linkAt (some (true, some (js, hs))) false) = DFrac.own 1 from rfl]
  icases osPathS_rootsOkB L R' c.dd _ jd0 $$ Hp with ⟨Hp, %hR⟩
  icases osPathS_rootInoW L R' c.dd _ jd0 jd hf.1 $$ Hp with ⟨%ej, Hp⟩
  obtain ⟨rfl, -⟩ := ej
  icases osPathS_cleanAbsB L R' c.dd _ jd0 $$ Hp with ⟨Hp, %hclA⟩
  have hsd : config.snapDirOf c.dd = child (child c.dd go!"member") go!"snap" := config.snapDirOf_cleanAbs hclA
  -- the member directory is code's `jm`
  ihave Hl0 := lvlRow_wk L jd0 hd go!"member" (some (jm', hm)) (probeAt none false) false
    (linkAt (some (true, some (js, hs))) false) false rfl rfl $$ Hl0
  icases lvlRow_spine L jd0 hd go!"member" (jm', hm) false $$ Hl0 with ⟨Hl0, #HsM⟩
  ihave %ejm := memberAtB_agree c L γR R' hR jd0 jm jm' hf.1 $$ [HpR HsM Hma]
  · iframe HpR HsM Hma
  subst ejm
  -- the member level's pending link joins code's quarters: the durable link
  have e1 : linkAt (some (true, some (js, hs))) true = true := rfl
  isimp only [orow_some, e1, probeAt_none, snapOf_none_true, snapGc_true, lvlRow_pend] at Hl1
  icases Hl1 with ⟨%hp1, Hcm, Htm, %h1, %hl1, Hc1⟩
  ihave %e := osNames_agree (L := atCtxD L) jm (.only [go!"snap"]) _ _ h1 hm' $$ Hc1 Hq
  have e' := e.symm
  subst e'
  ihave Hw := (osNames_halvesB L jm (.only [go!"snap"]) hm').2 $$ [Hc1 Hq]
  · iframe Hc1 Hq
  imod osNames_histCoh (L := atCtxD L) R' jm (.only [go!"snap"]) _ hm' hE $$ Hsi Hw with ⟨Hw, %hc⟩
  icases (osNames_halvesB L jm (.only [go!"snap"]) hm').1 $$ Hw with ⟨Hw, Hk⟩
  have hfrq := osNames_frac (L := atCtxD L) jm (.only [go!"snap"]) (1 : Qp).half.half (1 : Qp).half.half hm'
  rw [Qp.half_add_half] at hfrq
  icases hfrq.1 $$ Hk with ⟨Hk, -⟩
  imod crashK.osNames_persist jm (.only [go!"snap"]) _ _ $$ Hw with #Hw
  have hmem : (NameSet.only [go!"snap"]).Mem go!"snap" := by simp [NameSet.Mem]
  have hcl : CrashLeaves hm' jm go!"snap" (· = some (.dir js)) n := by
    intro K hK
    show hm'.valAfter jm K go!"snap" = some (.dir js)
    rw [valAfter_congr_ents hm' jm K (fun _ => True) go!"snap"
      (fun xe hxe => ⟨fun _ => trivial, fun _ => hK xe hxe (Nat.lt_of_lt_of_le (hc.1 xe hxe) hn)⟩),
      hc.2 (fun _ => True) (fun _ _ => trivial) go!"snap" hmem, hJ]
  ihave #HsS : osSpineDur (hG := ⟨G, atCtxD L⟩) jm [go!"snap"] js $$ []
  · rw [osSpineDur_cons jm go!"snap" [] js]
    iexists hm', js
    iframe Hw
    isplitr; · ipureintro; exact hJ
    isplitl
    · iunfold nameCrash
      iexists n
      iframe Hlb
      ipureintro; exact hcl
    · rw [osSpineDur_nil js js]; ipureintro; rfl
  ihave #Hsp := osSpineDur_join1U jd0 go!"member" [go!"snap"] jm js $$ HsM HsS
  -- the call permissions: half back at the root's key, a quarter each for the row and `dirR`
  have hsC := (Fs.osCallPerm_split (L := atCtxD L) (callKey R' (child c.dd go!"member")) (1 : Qp).half
    (1 : Qp).half).1
  rw [Qp.half_add_half] at hsC
  icases hsC $$ Hcp with ⟨Hck, Hcs⟩
  icases Fs.osCallPerm_unchild (L := atCtxD L) R' c.dd go!"member" _ jd0 (1 : Qp).half $$ Hp Hck with ⟨Hp, Hck⟩
  icases Fs.osCallPerm_child (L := atCtxD L) R' (child c.dd go!"member") go!"snap" _ jm (1 : Qp).half $$ HpM Hcs
    with ⟨HpM, Hcs⟩
  have hsC2 := (Fs.osCallPerm_split (L := atCtxD L) (callKey R' (child (child c.dd go!"member") go!"snap"))
    (1 : Qp).half.half (1 : Qp).half.half).1
  rw [Qp.half_add_half] at hsC2
  icases hsC2 $$ Hcs with ⟨Hcs1, Hcs2⟩
  ihave HpS := Fs.osPathS_child (L := atCtxD L) R' (child c.dd go!"member") go!"snap" (DFrac.own (1 : Qp).half.half)
    jm js hm' bootSnap.nameOk_snap hJ $$ HpM Hk
  rw [← hsd]
  -- the new directory's claim, whole, carved raw
  isimp only [orow_none, linkNew_true, orow_some] at Hos
  icases Hos with ⟨%hME, Ha, %-, HjS⟩
  obtain ⟨rfl, rfl, hW⟩ := hME
  ihave Hjw := (osNames_halvesB L js (.except []) hs).2 $$ [HjS Hjs]
  · iframe HjS Hjs
  imod snapDir_carveRaw (GF := GF) R' c.dd js (1 : Qp).half.half (1 : Qp).half.half hs n Em hE hdf hfs hcur hwr
    $$ Hsi Hlb HpS Hcs1 Hjw with ⟨Hdb, %h', Hdr, Htouch, Hfree⟩
  ihave Hraw := snapCrash.snapDirRawM_emptyI (GF := GF) R' (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) Rm
    js h' $$ Hdr Htouch Hfree Ha
  imod osNames_histCoh (L := atCtxD L) R' js (.only [go!"db"]) _ _ hE $$ Hsi Hdb with ⟨Hdb, %hcd⟩
  have hsl : settledLb js (hs.restrict js (.only [go!"db"])) n := by
    intro K hK b
    by_cases hb : (NameSet.only [go!"db"]).Mem b
    · have hbd : b = go!"db" := by simpa [NameSet.Mem] using hb
      subst hbd
      exact bootSnap.valAfter_committed hcd hb (fun xe hxe hw => by
          obtain ⟨xe', hxe', h1', h2, -⟩ := bootSnap.ents_of_restrict hxe
          rw [← h1']; exact hwr xe' hxe' _ (by decide) (h2 ▸ hw)) K
        (fun xe hxe hlt => hK xe.1 xe.2.1 xe.2.2 hxe hlt)
    · rw [valAfter_restrict_notW hs js _ K b hb]; exact (restrictN_lookup_not _ _ _ hb).symm
  have hdbn : (hs.restrict js (.only [go!"db"])).cur !! go!"db" = none := by
    show restrictN _ hs.cur !! go!"db" = none
    rw [restrictN_lookup _ _ _ (by simp [NameSet.Mem])]; exact hcur _
  -- the member level's row, durable, at its history off `snap`
  isimp only [lvlRow_some] at Hl0
  icases Hl0 with ⟨%hown, Hcd, Ht, -, Hlc, -⟩
  have htm : (NameSet.except [go!"snap"]).Mem go!".touch" := mem_exceptOne (by decide)
  imodintro
  isplitr [Hck]
  rotate_left
  · iexact Hck
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R', jd0, hd, some (jm, hm.restrict jm (.except [go!"snap"])),
    some (js, hs.restrict js (.only [go!"db"])), ∅, ∅
  isplitr
  · ipureintro
    exact ⟨hf.1, fun h0 => (by cases h0), fun _ h0 => (by cases h0), hf.2.2.2.1, probeAgree_none _ _ _ _⟩
  iframe HpR HpMp
  isplitl [Hcd Ht Hlc]
  · iapply lvlRow_wk L jd0 hd go!"member" (some (jm, hm.restrict jm (.except [go!"snap"]))) false
      (probeAt none false) false (linkAt none false) rfl rfl
    rw [lvlRow_some]
    iframe Hcd Ht HsM
    isplitr; · ipureintro; exact hown
    isplitl
    · simp only [linkCopy]
      icases Hlc with ⟨%hl, %hlf, #Hlc⟩
      iexists hl
      iframe Hlc
      ipureintro
      intro g x e2 e3 K hG hK
      cases e2; cases e3
      exact lvlFactK_restrict (hlf _ (jm, hm) rfl rfl K hG hK) _
    · iempintro
  isplitl [Hcm Htm]
  · isimp only [orow_some]
    iapply lvlRow_wk L jm (hm.restrict jm (.except [go!"snap"])) go!"snap"
      (snapOf (some (js, hs.restrict js (.only [go!"db"]))) none) false (probeAt none true) false
      (linkAt none true) rfl rfl
    rw [snapOf_none, snapGc_none, lvlRow_some]
    iframe Hcm HsS
    isplitl [Htm]
    · iapply lvlTouch_restrictB L hm jm _ htm false $$ Htm
    simp only [linkCopy, linkKeep, orow_none]
    first | iempintro | (isplitr <;> iempintro)
  isplitl [Hcs2 Hdb Hraw]
  · isimp only [orow_some]
    iexists none, n
    isplitr; · ipureintro; exact ⟨hW _, hsl⟩
    isplitr; · iunfold commitLbOr; iright; iexact Hlb
    iframe Hsp
    isplitl [Hcs2]
    · iunfold snapCallCB
      isplitr
      · ipureintro
        exact ⟨hR, config.pathFits_backendPathOf hdf, Robust.snapDirOf_joinPath_root hR hf.1⟩
      iexists (1 : Qp).half.half
      simp only [DataNU.toN]
      iexact Hcs2
    isplitl [Hdb]
    · iunfold rmWinRow; isimp only [orow_none]; iexact Hdb
    isplitr
    · iunfold dbRowP
      rw [hdb0]
      isimp only [orow_none]
      ipureintro; exact hdbn
    iexact Hraw
  iunfold dataRootCBw
  iexists jd0
  rw [show lvlDq (linkAt none false) = DFrac.own 1 from rfl]
  iframe Hp
  isimp only [orow_some]
  iexact Hsp

end closeS

end Skel
end etcd_dist
end EtcdGrove
end Perennial
