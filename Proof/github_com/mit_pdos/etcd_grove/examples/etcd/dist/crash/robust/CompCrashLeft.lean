/- Lean-first (no Rocq counterpart).

**`I_comp_crash`'s leftover-form crash boot** (H7-restcrash, 2026-12-09; plan `logs/h7/restcrash/comp-crash-plan.md`
§5 item 4): the file system's crash for a member not born (the data body before the backend's move), in the form a
fresh disk's leftovers take (`compLeftRows`), with one `memberWal_crashBoot`:

* `dataIdleSnap.law`: (temporary, the H7 lead's ruling 2026-12-09, option (B)) a fresh idle data directory at the new
  generation, whose crashed tree names `member/snap`, holds that path's durable spine. To be discharged by
  `dataBodyCrashAt`'s strengthened post (D11, option (A)).
* `compCrash_dataLeftF`: from the run's WAL keep, a WAL row `Rw` and its crash (`hW`, the WAL area's pieces at the new
  names to the caller's leftovers `Out W'`), the crash, `osInv`, the crash rest, three credits and the data body before
  the move: `Out W'`, the data at rest (`dataBody_crash`), and the data directory's path claim with its call permission
  or (`member/snap` present) its spine (`compLeftRows`' third row).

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
open Perennial.EtcdGrove.Robust (DataAbs DataPh dataBodyAt dataH osSpineDur)

section left
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The idle data directory's snapshot arm against the crashed tree** (the persistent tie D11's option (A) adds to
`dataBodyCrashAt`'s post, `dataSnapIdleTie`; this copy is what `dataIdleSnap.law` gives until then): the crashed tree
`V'` names no snapshot directory, or the data is born, or the data directory's `member/snap` is durable at `L'`. -/
def dataSnapIdleTieH (L' : GooseLocalGS GF) (c : Perennial.EtcdGrove.Robust.DataN) (V' : Fs.Hist) (born : Bool) :
    IProp GF :=
  iprop(⌜∀ J, Fs.lookupH c.R V' (config.snapDirOf c.dd) ≠ some (.dir J)⌝ ∨ ⌜born = true⌝ ∨
    ∃ jd js : Fs.Ino, ⌜(c.dd, jd) ∈ c.R⌝ ∗ osSpineDur (hG := ⟨G, atCtx L'⟩) jd [go!"member", go!"snap"] js)

instance dataSnapIdleTieH_persistent (L' : GooseLocalGS GF) (c : Perennial.EtcdGrove.Robust.DataN) (V' : Fs.Hist)
    (born : Bool) : Persistent (dataSnapIdleTieH (G := G) L' c V' born) := by
  unfold dataSnapIdleTieH; infer_instance

/-- **A crash's idle data directory is tied to the crashed tree's snapshot directory** (temporary named hypothesis,
the H7 lead's ruling 2026-12-09, option (B); to be discharged by `dataBodyCrashAt`'s strengthened post, D11's option
(A), which gives `dataSnapIdleTieH` directly). Why it is true: at `born = false`, `dataIdleFresh`'s arms without the
snapshot directory hold the whole claims on the data directory (and on `member`) whose current entries say `member`
(or `snap`) is absent; right after the crash, with nothing run at `L'`, the new generation's claims are those of the
crashed tree `V'` (`crashRest`'s `treeLeft`, the shared invariant's coherence), so when `V'` names `member/snap` the
idle is in its `member/snap` arm, which holds the spine (`dataMemberIdle`). -/
abbrev dataIdleSnap.law : Prop :=
  ∀ (Q : Fs.OsState → Fs.OsState → Prop) (L L' : GooseLocalGS GF) (D : List Fs.Ino) (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (cl : Perennial.EtcdGrove.Robust.DataCl GF) (born : Bool) (d' : DataAbs),
    ⊢ Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D true V' -∗
      Fs.osSharedInv (L := atCtx L') c.R -∗ Perennial.EtcdGrove.Robust.dataIdle L' c cl born d' ={⊤}=∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D true V' ∗
      Perennial.EtcdGrove.Robust.dataIdle L' c cl born d' ∗ dataSnapIdleTieH L' c V' born

/-- **The data directory's row of a crash-made fresh disk** (`compLeftRows`' third row, at the WAL handle's roots and
instances): the data directory's path claim, and its whole call permission or the durable spine `member/snap`. -/
def compDdRow (L' : GooseLocalGS GF) (h : WalH GF) (dd : GoString) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop(∃ jd : Fs.Ino, Fs.osPathS (L := atCtx L') h.R dd (DFrac.own 1) jd ∗
    (Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R dd) 1 ∨
      ∃ js : Fs.Ino, osSpineDur (hG := ⟨G, atCtx L'⟩) jd [go!"member", go!"snap"] js))

/-- **The components' file-system crash for a member not born, in the leftover form** (plan §5 item 4, before the
backend's move: `.first`/`.opened`). One `memberWal_crashBoot`: the WAL area's pieces at the new names `W'` (the crash
view, lock and crash tokens, `walAreaOk`, the area's reservation, the area root's path claim and whole call
permission) go with the WAL row `Rw` to the caller's leftovers `Out W'` (`hW`: `memberWalArea_leftC`'s three forms, or
area D's torn form); the data directory's call permission goes to the data body's crash (`dataBody_crash`) when the
crashed tree names `member/snap` (`dataSnapNew`'s rights), and is kept otherwise; the tie of the idle's arm to the tree
(`hIS`, `dataIdleSnap.law`) gives `compLeftRows`' third row (`compDdRow`) when the data is not born. -/
theorem compCrash_dataLeftF (L L' : GooseLocalGS GF) (h : WalH GF) (hext : h.ext = Sf)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist)
    (c : Perennial.EtcdGrove.Robust.DataN) (cl : Perennial.EtcdGrove.Robust.DataCl GF)
    (g : Perennial.EtcdGrove.Robust.DataG) (d : DataAbs) (ph : DataPh) (hph : ph.preMove = true)
    (hcR : c.R = h.R) (hne : c.dd ≠ h.r) (hr : (h.r, h.jr) ∈ h.R) (hia : WalFs.InArea h.r h.dir go!"wal")
    (hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"])
    (hfit : ∀ i, Fs.PathFits (snap.snapDBPath (config.snapDirOf c.dd) i))
    (hfs : ∃ cx, backend.theFs GF = some cx)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (hIS : dataIdleSnap.law (GF := GF))
    (Rw : IProp GF) (Out : WalFs.WalGS GF → IProp GF)
    (hW : ∀ W' : WalFs.WalGS GF, letI := h.ext; letI := h.semOk; letI := h.has;
      ⊢ WalFs.walCrashWal h.W W' -∗ WalFs.walUnlockedTok (W := W') -∗ WalFs.walCrashTok (W := W') -∗
        WalFs.walAreaOk (L := atCtx L') (W := W') walCodec walSrvMr h.R h.jr h.r -∗
        WalFs.walAreaRes (L := atCtx L') (W := W') h.jr -∗
        Fs.osPathS (L := atCtx L') h.R h.r (DFrac.own 1) h.jr -∗
        Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.r) 1 -∗ Rw ={⊤}=∗ Out W') :
    ⊢ srvWalKeep (hG := ⟨G, atCtx L⟩) h -∗ Rw -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      £ 1 -∗ £ 1 -∗ £ 1 -∗
      dataH (hG := ⟨G, atCtx L⟩) c cl g -∗ dataBodyAt (hG := ⟨G, atCtx L⟩) c cl g d ph -∗
      Perennial.EtcdGrove.Robust.dataUnbornIn (hG := ⟨G, atCtx L⟩) g ph ={⊤}=∗
      ∃ (W' : WalFs.WalGS GF) (d' : DataAbs) (born : Bool) (D2 : List Fs.Ino),
        ⌜W'.roots = h.R⌝ ∗ Out W' ∗
        ⌜Perennial.EtcdGrove.Robust.dataAbsCrash d d'⌝ ∗
        Perennial.EtcdGrove.Robust.dataUnbornOut (hG := ⟨G, atCtx L⟩) c g ph ∗
        Perennial.EtcdGrove.Robust.dataIdle L' c cl born d' ∗
        Perennial.EtcdGrove.Robust.dataCarryAt L' c cl g ph born d' ∗
        (if born then iprop(True) else compDdRow L' h c.dd) ∗
        Fs.osSharedInv (L := atCtx L') c.R ∗
        Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) D2 true V' := by
  iintro Hk Hrw #Hcr #Hos Hrest Hc1 Hc2 Hc3 #HH Hb Hun
  ihave %hjd := dataBodyAt_rootF L c cl g d ph hph $$ Hb
  obtain ⟨jd, hd⟩ := hjd
  rw [hcR] at hd
  obtain ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γ, md, γh⟩ := h
  simp only at hext hcR hd hne hr hia hW ⊢
  subst hext
  iunfold srvWalKeep at Hk
  icases Hk with ⟨Hwi, Hwt, #Hsh⟩
  imod Fs.osSharedInv_rootsOk (L := atCtx L) R (E := ⊤) (by simp) $$ Hsh with %hRok
  imod memberCrash.memberWal_crashBoot L L'
      ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γ, md, γh⟩ Q hQ V' []
      (by simp) hr hrb henc ⊤ (by simp) (by simp) $$ [Hwi Hwt] Hcr Hos Hrest
    with ⟨%W', %D', Hcw, Hu, Hct', #Hok', Hres, -, Hall, #Hsh', -, Hperms, %hp, Hrest⟩
  · iunfold srvWalKeep
    isplitl [Hwi]; · iexact Hwi
    isplitl [Hwt]; · iexact Hwt
    iexact Hsh
  obtain ⟨hWR, hwf, hV2, hD'⟩ := hp
  have hjne : jd ≠ jr := by
    intro e; subst e
    exact hne (congrArg Prod.fst (FromMathlib.inj_on_of_nodup_map hRok.2.1 hd hr rfl))
  have hroot : ∀ jd', (c.dd, jd') ∈ R → jd' = jd := fun jd' h' =>
    congrArg Prod.snd (FromMathlib.inj_on_of_nodup_map hRok.1 h' hd rfl)
  have hnok : ∀ c' ∈ [go!"member", go!"snap"], Perennial.NameOk c' := by
    intro c' hc
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
    rcases hc with rfl | rfl
    · exact memberCrash.nameOk_member
    · exact bootSnap.nameOk_snap
  have hlkw : Fs.lookupH R V' (config.snapDirOf c.dd) =
      Fs.walk V'.now (.dir jd) [go!"member", go!"snap"] := by
    rw [hsd]
    unfold Fs.lookupH
    rw [Fs.lookup_joinPath (st := Fs.Hist.st R V') hRok hd (cs := [go!"member", go!"snap"]) hnok, Fs.histSt_tree]
  have hlk : ∀ jd jm J, (c.dd, jd) ∈ c.R → V'.now.entry jd go!"member" = some (.dir jm) →
      V'.now.entry jm go!"snap" = some (.dir J) → Fs.lookupH c.R V' (config.snapDirOf c.dd) = some (.dir J) := by
    intro jd' jm' J' hjd' h1' h2'
    rw [hcR] at hjd' ⊢
    obtain rfl := hroot jd' hjd'
    rw [hlkw]
    simp only [Fs.walk, h1', h2']
  have hDf : ∀ jd, (c.dd, jd) ∈ c.R → ∀ i ∈ D' ++ [], ∀ j b, WalFs.TDesc V'.now jd j →
      V'.now.entry j b ≠ some (.file i) := by
    intro jd' hjd' i hi j b hdesc hx
    rw [hcR] at hjd'
    obtain rfl := hroot jd' hjd'
    rw [List.append_nil] at hi
    obtain ⟨J0, b0, a0, he0, hj0⟩ := hD' i hi
    obtain ⟨rfl, -⟩ := hwf.2.2.2.2 j b J0 b0 _ hx he0
    exact EtcdGrove.tDesc_two_roots hwf hr hd hjne hdesc (.step _ _ _ .refl hj0)
  have hwfc : Fs.TreeWf c.R V'.now := by rw [hcR]; exact hwf
  -- the area root's and the data directory's claims and call permissions
  imod Fs.osPathS_root (L := atCtx L') R r jr (DFrac.own 1) hr (by simp) $$ Hsh' with Hpr
  imod Fs.osPathS_root (L := atCtx L') R c.dd jd (DFrac.own 1) hd (by simp) $$ Hsh' with Hpd
  icases memberCrash.osCallPerms_two (hG := ⟨G, atCtx L'⟩) R c.dd r c.dd r jd jr hRok hd hr hne (.inl rfl) (.inl rfl)
    $$ Hperms with ⟨Hcd, Hcr'⟩
  have hkeyS : Fs.callKey R (config.snapDirOf c.dd) = Fs.callKey R c.dd := by
    rw [Fs.callKey_eq hRok hd (by rw [hsd]; exact Fs.isUnder_joinPath _ _), Fs.callKey_eq hRok hd (.inl rfl)]
  -- the WAL's leftovers
  imod hW W' $$ Hcw Hu Hct' Hok' Hres Hpr Hcr' Hrw with HOut
  ihave #Hshc : Fs.osSharedInv (L := atCtx L') c.R $$ []
  · rw [hcR]; iexact Hsh'
  ihave Hkept : iprop(if ph.preMove then iprop(True) else
      snapCrash.snapDirKept (hG := ⟨G, atCtx L⟩) c.R V' (config.snapDirOf c.dd)) $$ []
  · simp only [hph, ↓reduceIte]; ipureintro; trivial
  by_cases hJex : ∃ J, Fs.lookupH R V' (config.snapDirOf c.dd) = some (.dir J)
  · obtain ⟨J, hJ⟩ := hJex
    rw [hlkw] at hJ
    obtain ⟨jm, h1, h2⟩ := memberCrash.walk_two hJ
    rw [← hlkw] at hJ
    obtain ⟨hb1, hb2, hb3⟩ := crashK.spine_bootRest hwf hr hd hjne h1 h2
    obtain ⟨-, -, -, -, hdJ, hmJ⟩ := memberCrash.spineDirs hwf hd h1 h2
    icases (BigSepL.bigSepL_perm (List.perm_cons_erase hb3)).1 $$ Hall with ⟨HJ, HJs⟩
    ihave Hsn : Perennial.EtcdGrove.Robust.dataSnapNew L' c V' $$ [HJ Hcd]
    · simp only [Perennial.EtcdGrove.Robust.dataSnapNew, Perennial.EtcdGrove.Robust.dataSnapOwnJ]
      iright
      iexists J
      isplitr; · ipureintro; rw [hcR]; exact hJ
      isplitl [Hcd]
      · isplitr; · iexact Hos
        rw [hcR, hkeyS]; iexact Hcd
      iexact HJ
    have hcov : ∀ jd, (c.dd, jd) ∈ c.R → jd ∈ (WalFs.bootRest V'.now jr).erase J ∧
        ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ (WalFs.bootRest V'.now jr).erase J := by
      intro jd' hjd'
      rw [hcR] at hjd'
      obtain rfl := hroot jd' hjd'
      refine ⟨(List.mem_erase_of_ne hdJ).2 hb1, fun jm' h1' => ?_⟩
      rw [h1] at h1'
      simp only [Option.some.injEq, Fs.Node.dir.injEq] at h1'
      subst h1'
      exact (List.mem_erase_of_ne hmJ).2 hb2
    imod Perennial.EtcdGrove.Robust.dataBody_crash ph Q L L' (D' ++ []) true V' _ c cl g d hA1 hfs hV2 hwfc hcov hlk
        hsd hfit hDf $$ Hrest Hcr Hshc Hc1 Hc2 Hc3 HJs Hkept Hsn HH Hb Hun
      with ⟨%d', %born, %D2, %hdc, Hout, Hidle, Hcarry, Hrest⟩
    imod hIS Q L L' (D2 ++ (D' ++ [])) V' c cl born d' $$ Hrest Hshc Hidle with ⟨Hrest, Hidle, #Htie⟩
    imodintro
    iexists W', d', born, D2 ++ (D' ++ [])
    isplitr; · ipureintro; exact hWR
    isplitl [HOut]; · iexact HOut
    isplitr; · ipureintro; exact hdc
    isplitl [Hout]; · iexact Hout
    isplitl [Hidle]; · iexact Hidle
    isplitl [Hcarry]; · iexact Hcarry
    isplitl [Hpd]
    · cases born with
      | true => simp only [↓reduceIte]; ipureintro; trivial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iunfold dataSnapIdleTieH at Htie
        icases Htie with (%hn | %hb | ⟨%jd', %js, %hjd', #Hsp⟩)
        · exact absurd (hcR ▸ hJ) (hn J)
        · cases hb
        · rw [hcR] at hjd'
          obtain rfl := hroot jd' hjd'
          iunfold compDdRow
          iexists jd'
          isplitl [Hpd]; · iexact Hpd
          iright; iexists js; iexact Hsp
    isplitr; · iexact Hshc
    iexact Hrest
  · ihave Hsn : Perennial.EtcdGrove.Robust.dataSnapNew L' c V' $$ []
    · simp only [Perennial.EtcdGrove.Robust.dataSnapNew]
      ileft; ipureintro
      intro J hJ; exact hJex ⟨J, by rw [← hcR]; exact hJ⟩
    have hcov : ∀ jd, (c.dd, jd) ∈ c.R → jd ∈ WalFs.bootRest V'.now jr ∧
        ∀ jm, V'.now.entry jd go!"member" = some (.dir jm) → jm ∈ WalFs.bootRest V'.now jr := by
      intro jd' hjd'
      rw [hcR] at hjd'
      obtain rfl := hroot jd' hjd'
      have hjdm : jd' ∈ V'.now := hwf.1 jd' (.root _ jd' hd)
      refine ⟨crashK.mem_bootRest_desc hwf hr hd hjne .refl hjdm, fun jm' h1' => ?_⟩
      have hjm : jm' ∈ V'.now := (hwf.2.2.1 jd' go!"member" _ h1').2 jm' (by simp [Fs.Node.dirIno])
      exact crashK.mem_bootRest_desc hwf hr hd hjne (.step _ _ _ .refl h1') hjm
    imod Perennial.EtcdGrove.Robust.dataBody_crash ph Q L L' (D' ++ []) true V' _ c cl g d hA1 hfs hV2 hwfc hcov hlk
        hsd hfit hDf $$ Hrest Hcr Hshc Hc1 Hc2 Hc3 Hall Hkept Hsn HH Hb Hun
      with ⟨%d', %born, %D2, %hdc, Hout, Hidle, Hcarry, Hrest⟩
    imodintro
    iexists W', d', born, D2 ++ (D' ++ [])
    isplitr; · ipureintro; exact hWR
    isplitl [HOut]; · iexact HOut
    isplitr; · ipureintro; exact hdc
    isplitl [Hout]; · iexact Hout
    isplitl [Hidle]; · iexact Hidle
    isplitl [Hcarry]; · iexact Hcarry
    isplitl [Hpd Hcd]
    · cases born with
      | true => simp only [↓reduceIte]; ipureintro; trivial
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iunfold compDdRow
        iexists jd
        isplitl [Hpd]; · iexact Hpd
        ileft; iexact Hcd
    isplitr; · iexact Hshc
    iexact Hrest

end left

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
