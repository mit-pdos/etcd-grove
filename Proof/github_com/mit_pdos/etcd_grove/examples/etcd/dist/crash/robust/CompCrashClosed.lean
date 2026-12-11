/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3; H7-crashY, branch `robust-scaffold-crashy/2026-12-09`, not for landing).** The crash of a
member whose run's keep slot is in arm (ii) with the WAL store **closed** (`walHdlP`: no `srvWalKeep`), route (α) of the
assembly plan (`logs/h7/crashbody/assembly-plan.md`, item (Y)): the WAL store's closed arm (`walClosedK`, holding the
area's crash token) and the area's persistent invariants (`walAreaInv`, beside the store) crash the WAL area themselves.

* `walAreaInv_of_ok`: the new generation's `walAreaOk` (what `walBootCrash` gives) holds the area's `walAreaInv`.
* `compCrash_treeClosed`: `compCrash_tree` for the closed store. In place of `srvWalKeep h`, its pieces: `walAreaInv a`
  (the WAL invariant, the roots' shared invariant) and the closed arm's crash token. The WAL area is crashed as in
  `memberWal_crashBoot` (`walInv_crash`, `crashRest_treeS'`, `walBootCrash`), and the closed arm's files crash to
  `walRepC` at the NEW generation `L'` (`walClosed_crash_coreD` at `⟨G, atCtx L'⟩`, given the WAL directory's call
  permission's half there). Out: the new disk's WAL conjuncts (`walRepC {a with W := W'} w'` at a `walAbsCrash`
  successor, tagged with the kept history (`walRepCD … walClosedKept`, #92 n4b), `walCrashTok W'`, `walAreaInv {a with W := W'}`, `W'.roots = a.R`), the other half of the WAL directory's
  call permission, and the data side exactly as `compCrash_tree` gives it.
* `compCrash_dataClosed`: `compCrash_treeClosed` composed with `dataBody_crash` at three credits (as `compCrash_data`).

(Why not `walRepR_closed_crashA`: its wand takes the call permission and gives `walRepC` at the OLD generation's
`hG`, the one its `crashed` pins; the new disk needs both at `L'`. Its `walInv_crash` step is redone here, and its core
`walClosed_crash_core`, which takes no `crashed`, is used at `L'`; the closed arm's WAL ghost pieces name only `a.W`.)

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepC walRepCD walClosedKept walAbsCrash WalAbs DataAbs DataPh dataBodyAt dataH)

section closed
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The area's invariants out of `walAreaOk`** (the new disk's `walAreaInv a'`, from what `walBootCrash` gives at the
new generation): `walAreaOk` holds the WAL invariant and the roots' shared invariant; (Q3) the area root's durability
at the new names is the old copy carried across the crash (`dirDurable_crash_keep`). -/
theorem walAreaInv_of_ok (L : GooseLocalGS GF) (a : WalA GF) :
    letI := a.ext; letI := a.semOk; letI := a.has
    WalFs.walAreaOk (L := atCtx L) (W := a.W) walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable (W := a.W) a.r ⊢
      Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold WalFs.walAreaOk Perennial.EtcdGrove.Robust.walAreaInv
  iintro ⟨⟨#Hi, -, #Hs, -⟩, #Hd⟩
  iframe Hi Hs Hd

/-- **The components' file-system crash with the WAL store closed** (plan item (Y), route (α)): `compCrash_tree` with
`srvWalKeep h` replaced by its pieces at the closed store, the area's invariants `walAreaInv a` and the closed arm
`walClosedK` (which holds the area's crash token), and the closed arm's crash done at the new generation. From those, the
crash, the next generation's `osInv`, the crash rest, and the data directory's durable spine `jd/member/snap` to `J`:
the new disk's WAL conjuncts at a new generation `W'` of the WAL's names (`W'.roots = a.R`, `walRepC` at `L'` at a
`walAbsCrash` successor `w'`, the crash token, `walAreaInv` at `L'`), the WAL directory's call permission's other half at
`L'`, and, as `compCrash_tree`: the next generation's shared invariant at `c.R`, the whole claims `Js`, `snapDirKept`,
`dataSnapNew`'s directory arm, `dataBodyCrashAt`'s pure premises, and the crash rest with the WAL area's files taken,
switched. The geometry and `hfs`, `hrb`, `henc` are `compCrash_tree`'s premises, at the area `a`. -/
theorem compCrash_treeClosed (L L' : GooseLocalGS GF) (a : WalA GF) (hext : a.ext = Sf)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (jd J : Fs.Ino) (hcR : c.R = a.R) (hd : (c.dd, jd) ∈ a.R)
    (hne : c.dd ≠ a.r) (hr : (a.r, a.jr) ∈ a.R) (hia : WalFs.InArea a.r a.dir go!"wal")
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfs : ∃ cx, backend.theFs GF = some cx)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) (w : WalAbs) :
    ⊢ Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗
      Perennial.EtcdGrove.Robust.walClosedK a iw Hs dr ic w -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      osSpineDur (hG := ⟨G, atCtx L⟩) jd [go!"member", go!"snap"] J ={⊤}=∗
      ∃ (W' : WalFs.WalGS GF) (w' : WalAbs) (D' Js : List Fs.Ino),
        ⌜W'.roots = a.R ∧ walAbsCrash w w'⌝ ∗
        walRepCD (hG := ⟨G, atCtx L'⟩) { a with W := W' } (fun Hc => iprop(⌜walClosedKept Hs dr Hc⌝)) w' ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := W')) ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L'⟩) { a with W := W' } ∗
        (letI := a.ext; letI := a.semOk; letI := a.has;
          Fs.osCallPerm (L := atCtx L') (Fs.callKey a.R a.dir) (1 : Qp).half) ∗
        Fs.osSharedInv (L := atCtx L') c.R ∗
        ([∗list] j ∈ Js, Fs.osNames (L := atCtx L') j (.except []) (DFrac.own 1) (Fs.namesOf V' j (.except []))) ∗
        snapCrash.snapDirKept (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd) ∗
        Perennial.EtcdGrove.Robust.dataSnapNew L' c V' ∗
        ⌜V'.2 = [] ∧ Fs.TreeWf c.R V'.now ∧
          (∀ jd, (c.dd, jd) ∈ c.R → jd ∈ Js ∧ ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ Js) ∧
          (∀ jd jm J, (c.dd, jd) ∈ c.R → V'.now.entry jd go!"member" = some (.dir jm) →
            V'.now.entry jm go!"snap" = some (.dir J) → Fs.lookupH c.R V' (config.snapDirOf c.dd) = some (.dir J)) ∧
          (∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D' ++ [], ∀ j b, WalFs.TDesc V'.now jd j →
            V'.now.entry j b ≠ some (.file i))⌝ ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) (D' ++ []) true V' := by
  obtain ⟨cx, hcx⟩ := hfs
  have hcS : cx.S = Sf := cx.has.sem_eq.symm.trans Hf.sem_eq
  have hnf : @backend.FsNoErrAll Sf := hcS ▸ cx.ne
  have hfsA := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := hnf)
  have hkept : snapCrash.snapDirKept (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd) =
      snapCrash.snapDirKeptF (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd) :=
    backend.onFs_some hfsA _
  rw [hkept]
  obtain ⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩ := a
  simp only at hext hcR hd hne hr hia ⊢
  subst hext
  rcases w with _ | ⟨md, _ | ⟨c0, H⟩, m⟩
  · iintro - - Hk
    simp only [Perennial.EtcdGrove.Robust.walClosedK]
    iexfalso; iexact Hk
  · iintro - - Hk
    simp only [Perennial.EtcdGrove.Robust.walClosedK]
    iexfalso; iexact Hk
  iintro #Hai #Hcr Hk #Hos Hrest #Hsp
  simp only [Perennial.EtcdGrove.Robust.walClosedK]
  icases Hk with ⟨%d, %σ, Hd, #Hn, #Hsy, Ht, %hf⟩
  iunfold Perennial.EtcdGrove.Robust.walAreaInv at Hai
  icases Hai with ⟨#Hinv, #Hsh, #Hdd⟩
  imod Fs.osSharedInv_rootsOk (L := atCtx L) R (E := ⊤) (by simp) $$ Hsh with %hRok
  -- the data directory's spine, read before the WAL area's crash (as `compCrash_tree`)
  imod memberCrash.osSpineDur_crash Q (atCtx L) (atCtx L') [] false V' R ⊤ (by simp) [go!"member", go!"snap"] jd J
    $$ Hsh Hrest Hsp with ⟨%hw, Hrest⟩
  obtain ⟨jm, h1, h2⟩ := memberCrash.walk_two hw
  ihave #Hpd : osPathDur (hG := ⟨G, atCtx L⟩) R (config.snapDirOf c.dd) J $$ []
  · iunfold osPathDur
    iexists c.dd, jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hd, ?_, hsd⟩
      intro c' hc
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with rfl | rfl
      · exact memberCrash.nameOk_member
      · exact bootSnap.nameOk_snap
    iexact Hsp
  imod memberCrash.osPathDur_lookup Q (atCtx L) (atCtx L') [] false V' R ⊤ (by simp) _ J $$ Hsh Hrest Hpd
    with ⟨%hJ, Hrest⟩
  ihave #Hkr := memberCrash.snapDirKeptR_of (atCtx L) R V' _ J hJ $$ Hpd
  -- the WAL area's crash boot (`memberWal_crashBoot`'s body, from the area's pieces)
  imod WalFs.walInv_crash walCodec walCodec_ok walSrvMr Q hQ ⟨G.gooseAllG⟩ (atCtx L) (atCtx L') W R jr r V' []
    (by simp) ⊤ (by simp) (by simp) $$ Hinv Hcr Ht Hsh Hrest
    with ⟨%W', %s', %D', Hcw, %hp, Hst, -, Hu, Hct', Hbf, Hrest⟩
  icases WalFs.dirDurable_crash_keep W W' r $$ Hcw Hdd with ⟨Hcw, #Hdd'⟩
  obtain ⟨hWR, -, -, hbd, hdr, hwf0, hx, hfr, hD'0⟩ := hp
  imod Fs.crashRest_treeS' Q (atCtx L) (atCtx L') (D' ++ []) V' R ⊤ (by simp) $$ Hsh Hrest
    with ⟨%hV2, Hsh', Hrest⟩
  iunfold Fs.osShared at Hsh'
  icases Hsh' with ⟨#Hsh1, #Hab, Hperms, -, Hall⟩
  imod WalFs.walBootCrash walCodec walCodec_ok walSrvMr (atCtx L') W' R jr r s' V' hV2 hRok hr hwf0
    hbd hdr (WalFs.bootFo_of hx hfr) hrb henc hWR ⊤ (by simp) $$ Hos Hsh1 Hab Hst Hbf Hall
    with ⟨#Hok', -, -, Hall⟩
  have hwf := hwf0
  have hD' := hD'0
  have hjne : jd ≠ jr := by
    intro e; subst e
    exact hne (congrArg Prod.fst (FromMathlib.inj_on_of_nodup_map hRok.2.1 hd hr rfl))
  obtain ⟨hb1, hb2, hb3⟩ := crashK.spine_bootRest hwf hr hd hjne h1 h2
  obtain ⟨-, -, -, -, hdJ, hmJ⟩ := memberCrash.spineDirs hwf hd h1 h2
  icases (BigSepL.bigSepL_perm (List.perm_cons_erase hb3)).1 $$ Hall with ⟨HJ, HJs⟩
  icases memberCrash.osCallPerms_two (hG := ⟨G, atCtx L'⟩) R c.dd r (config.snapDirOf c.dd) r jd jr hRok hd hr hne
    (by rw [hsd]; exact Fs.isUnder_joinPath _ _) (.inl rfl) $$ Hperms with ⟨Hcs, Hcw'⟩
  have hk := memberCrash.walDir_callKey R r dir jr hRok hr hia
  icases (Fs.osCallPerm_halves (L := atCtx L') (Fs.callKey R r) 1).1 $$ Hcw' with ⟨Hc1, Hc2⟩
  rw [← hk]
  -- the closed arm's files at the new generation
  icases Perennial.EtcdGrove.Robust.walClosed_crash_coreD (hG := ⟨G, atCtx L'⟩)
      ⟨_, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩ W' iw Hs dr ic md c0 H m d σ hf
      $$ [Hcw Hd Hu Hc1] with ⟨%w', %hwc, Hrep⟩
  · isplitl [Hcw]; · iexact Hcw
    isplitl [Hd]; · iexact Hd
    isplitr; · iexact Hn
    isplitr; · iexact Hsy
    isplitl [Hu]; · iexact Hu
    iexact Hc1
  imodintro
  iexists W', w', D', (WalFs.bootRest V'.now jr).erase J
  isplitr; · ipureintro; exact ⟨hWR, hwc⟩
  isplitl [Hrep]; · iexact Hrep
  isplitl [Hct']; · iexact Hct'
  isplitr
  · iapply walAreaInv_of_ok L' ⟨_, semOk, has, W', Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩
    iframe Hok' Hdd'
  isplitl [Hc2]; · iexact Hc2
  rw [hcR]
  isplitr; · iexact Hsh1
  isplitl [HJs]; · iexact HJs
  isplitr
  · iunfold snapCrash.snapDirKeptF; iunfold memberCrash.snapDirKeptR at Hkr; iexact Hkr
  isplitl [HJ Hcs]
  · simp only [Perennial.EtcdGrove.Robust.dataSnapNew, Perennial.EtcdGrove.Robust.dataSnapOwnJ]
    iright
    iexists J
    isplitr; · ipureintro; rw [hcR]; exact hJ
    isplitl [Hcs]
    · isplitr; · iexact Hos
      rw [hcR]; iexact Hcs
    iexact HJ
  isplitr
  · ipureintro
    have hroot : ∀ jd', (c.dd, jd') ∈ R → jd' = jd := fun jd' h' =>
      congrArg Prod.snd (FromMathlib.inj_on_of_nodup_map hRok.1 h' hd rfl)
    refine ⟨hV2, hwf, ?_, ?_, ?_⟩
    · intro jd' hjd'
      obtain rfl := hroot jd' hjd'
      refine ⟨(List.mem_erase_of_ne hdJ).2 hb1, fun jm' h1' => ?_⟩
      rw [h1] at h1'
      simp only [Option.some.injEq, Fs.Node.dir.injEq] at h1'
      subst h1'
      exact (List.mem_erase_of_ne hmJ).2 hb2
    · intro jd' jm' J' hjd' h1' h2'
      obtain rfl := hroot jd' hjd'
      rw [hsd]
      unfold Fs.lookupH
      rw [Fs.lookup_joinPath (st := Fs.Hist.st R V') hRok hd (cs := [go!"member", go!"snap"]) (by
        intro c' hc
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
        rcases hc with rfl | rfl
        · exact memberCrash.nameOk_member
        · exact bootSnap.nameOk_snap)]
      rw [Fs.histSt_tree]
      simp only [Fs.walk, h1', h2']
    · intro jd' hjd' i hi j b hdesc hx'
      obtain rfl := hroot jd' hjd'
      rw [List.append_nil] at hi
      obtain ⟨J0, b0, a0, he0, hj0⟩ := hD' i hi
      obtain ⟨rfl, -⟩ := hwf.2.2.2.2 j b J0 b0 _ hx' he0
      exact EtcdGrove.tDesc_two_roots hwf hr hd hjne hdesc (.step _ _ _ .refl hj0)
  iexact Hrest

/-- **The components' crash with the WAL store closed, data body included** (plan item (Y) composed with
`dataBody_crash`, as `compCrash_data`): the body's spine (`dataBodyAt_spine`), `compCrash_treeClosed`, and
`dataBody_crash` at three credits. Out: the new disk's WAL conjuncts at `W'` (`walRepC` at `L'` at a `walAbsCrash`
successor, the crash token, `walAreaInv`, `W'.roots = a.R`), the WAL directory's call permission's other half, and the
data directory at rest at a `dataAbsCrashP` successor (D10: at an open arm, the payload's backend; consumed by nobody), carried. -/
theorem compCrash_dataClosed (L L' : GooseLocalGS GF) (a : WalA GF) (hext : a.ext = Sf)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (cl : Perennial.EtcdGrove.Robust.DataCl GF)
    (g : Perennial.EtcdGrove.Robust.DataG) (d : DataAbs) (ph : DataPh) (hph : ph ≠ .first ∧ ph ≠ .opened)
    (hcR : c.R = a.R) (hne : c.dd ≠ a.r) (hr : (a.r, a.jr) ∈ a.R) (hia : WalFs.InArea a.r a.dir go!"wal")
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, Fs.PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hfs : ∃ cx, backend.theFs GF = some cx)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) (w : WalAbs) :
    ⊢ Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) a -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗
      Perennial.EtcdGrove.Robust.walClosedK a iw Hs dr ic w -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      £ 1 -∗ £ 1 -∗ £ 1 -∗
      dataH (hG := ⟨G, atCtx L⟩) c cl g -∗ dataBodyAt (hG := ⟨G, atCtx L⟩) c cl g d ph -∗
      Perennial.EtcdGrove.Robust.dataUnbornIn (hG := ⟨G, atCtx L⟩) c g ph ={⊤}=∗
      ∃ (W' : WalFs.WalGS GF) (w' : WalAbs) (d' : DataAbs) (born : Bool) (D2 : List Fs.Ino),
        ⌜W'.roots = a.R ∧ walAbsCrash w w'⌝ ∗
        walRepCD (hG := ⟨G, atCtx L'⟩) { a with W := W' } (fun Hc => iprop(⌜walClosedKept Hs dr Hc⌝)) w' ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := W')) ∗
        Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L'⟩) { a with W := W' } ∗
        (letI := a.ext; letI := a.semOk; letI := a.has;
          Fs.osCallPerm (L := atCtx L') (Fs.callKey a.R a.dir) (1 : Qp).half) ∗
        ⌜Perennial.EtcdGrove.Robust.dataAbsCrashP ph d d'⌝ ∗ Perennial.EtcdGrove.Robust.dataUnbornOut (hG := ⟨G, atCtx L⟩) c g ph ∗
        Perennial.EtcdGrove.Robust.dataIdle L' c cl born d' ∗
        Perennial.EtcdGrove.Robust.dataCarry L' c cl born d' ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D2 true V' := by
  iintro #Hai #Hcr Hk #Hos Hrest Hc1 Hc2 Hc3 #HH Hb Hun
  icases dataBodyAt_spine L c cl g d ph hph $$ Hb with ⟨Hb, %jd, %J, %hd, #Hsp⟩
  rw [hcR] at hd
  imod compCrash_treeClosed L L' a hext Q hQ V' c jd J hcR hd hne hr hia hsd hfs hrb henc iw Hs dr ic w
      $$ Hai Hcr Hk Hos Hrest Hsp
    with ⟨%W', %w', %D', %Js, %hW, Hrep, Hct, Hai', Hcp, #Hsh', HJs, Hkept, Hsn, %hp, Hrest⟩
  obtain ⟨hV2, hwf, hcov, hlk, hD⟩ := hp
  have hpm : ph.preMove = false := by cases ph <;> simp_all [DataPh.preMove]
  ihave Hkept : iprop(if ph.preMove then iprop(True) else
      snapCrash.snapDirKept (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd)) $$ [Hkept]
  · simp only [hpm, Bool.false_eq_true, ↓reduceIte]; iexact Hkept
  imod Perennial.EtcdGrove.Robust.dataBody_crash ph Q L L' (D' ++ []) true V' Js c cl g d hA1 hfs hV2 hwf hcov hlk
      hsd hfit hD $$ Hrest Hcr Hsh' Hc1 Hc2 Hc3 HJs Hkept Hsn HH Hb Hun
    with ⟨%d', %born, %D2, %hdc, Hout, Hidle, Hcarry, #Htie, Hrest⟩
  imodintro
  iexists W', w', d', born, D2 ++ (D' ++ [])
  isplitr; · ipureintro; exact hW
  isplitl [Hrep]; · iexact Hrep
  isplitl [Hct]; · iexact Hct
  isplitl [Hai']; · iexact Hai'
  isplitl [Hcp]; · iexact Hcp
  isplitr; · ipureintro; exact hdc
  isplitl [Hout]; · iexact Hout
  isplitl [Hidle]; · iexact Hidle
  isplitl [Hcarry]; · iapply Perennial.EtcdGrove.Robust.dataCarryAt_ne_first L' c cl g ph born d' hph.1 $$ Hcarry
  iexact Hrest

end closed

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
