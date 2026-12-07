/-
Clearing a file's sync cut (`OsMeta.cut`), a ghost step (Lean-first, no Rocq counterpart).
Also the sync that clears it in its own step (`wp_osFsync2C`, `wp_osFsyncDC`) and its converse,
bytes of a file with no cut and none short of durable are durable (`wp_osBytesDur`).

A sync without the bytes (`wp_osFsyncB`, `OsMeta.bsynced`) sets the cut: the byte resources'
candidates then relate to the state's through it (`CandRel`), not equal to them. A byte-ful sync
keeps the cut as it was. The cut can be cleared again once every byte of the file is durable both
ways: the `OsMeta` whole (no change in flight) with no byte outside `[dlo, dhi)` short of durable
(`dhi ≤ dlo`: `MetaOk.dur` makes each of the state's bytes below the size its page-cache value
alone, stamped 0, as after a byte-ful sync, `OsMeta.synced`), and every byte resource of the file
held, each `durB` (its value alone, stamped 0): the two then agree exactly (`CandRel none`). Nothing
else in the ghost state reads the cut (`MetaOk` does not mention it), so the files' coherence holds
with it cleared (`osCoh_clearCut`). As a ghost step on the state interpretation, it happens before a
step of the program (`wp_osClearCut`).
-/
module

public import GooseLang.Ext.Fs.Specs

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode
open goose_heap

/-- **The files' coherence with the cut of the file `i` cleared**: no change in flight on it, no
byte below its size short of durable (`dhi ≤ dlo`), and every byte resource of it durable. -/
theorem osCoh_clearCut {st : OsState} {Γb Γm Γf Γt} (hcoh : OsCoh st Γb Γm Γf Γt) {i : Ino}
    {m : OsMeta} (hm : Γm !! i = some m) (hnt : ∀ t ti, Γt !! t = some ti → ti.ino ≠ i)
    (hdur : m.dhi ≤ m.dlo) (hb : ∀ b x, Γb !! (i, b) = some x → x = durB x.1) :
    OsCoh st Γb (<[i := { m with cut := none }]> Γm) Γf Γt := by
  obtain ⟨f, hf, hmo⟩ := hcoh.meta_some i m hm
  refine { hcoh with
    meta_dom := fun q => ?_
    meta_some := fun q m' h => ?_
    bytes := fun q b x hx => ?_
    tok_meta := fun t ti h => ?_
    cut_le := fun q m' c h hc => ?_ }
  · rw [GMap.lookup_insert_eq_iff]
    split
    · rename_i hq; subst hq
      simp [hf]
    · exact hcoh.meta_dom q
  · rw [GMap.lookup_insert_eq_iff] at h
    split at h
    · rename_i hq; subst hq; cases h
      exact ⟨f, hf, ⟨hmo.size, hmo.lo, hmo.hi, hmo.maps, hmo.targets, hmo.dur, hmo.zf, hmo.tail,
        hmo.cz, hmo.zc, hmo.ce, hmo.xs⟩⟩
    · exact hcoh.meta_some q m' h
  · obtain ⟨f1, hf1, hb1, hx1, hx2, hrel⟩ := hcoh.bytes q b x hx
    refine ⟨f1, hf1, hb1, hx1, hx2, ?_⟩
    by_cases hq : q = i
    · subst hq
      have hcut : cutOf (<[q := { m with cut := none }]> Γm) q = none := by
        simp [cutOf]
      rw [hcut]
      simp only [OsState.file, hf, Option.some.injEq] at hf1
      subst hf1
      have hc := hmo.dur b hb1 (by omega)
      have hx' := hb b x hx
      show f.cand b = x.2
      rw [hc, hx']
      rw [hx1]
    · have hcut : cutOf (<[i := { m with cut := none }]> Γm) q = cutOf Γm q := by
        unfold cutOf; rw [GMap.lookup_insert_ne _ _ (Ne.symm hq)]
      rw [hcut]; exact hrel
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm (hnt t ti h))]
    exact hcoh.tok_meta t ti h
  · rw [GMap.lookup_insert_eq_iff] at h
    split at h
    · cases h; simp at hc
    · exact hcoh.cut_le q m' c h hc

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext]
  [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}
attribute [local instance] Classical.propDecidable

/-- **Clearing the cut of the file `i`**, before a step of a non-value `e`: with its whole `OsMeta`
`m`, none of its bytes below the size short of durable (`m.dhi ≤ m.dlo`, as after a byte-ful sync,
`OsMeta.synced`), and all of its bytes (`xs`, from 0 to the size), each durable (`durB`), the
`OsMeta` becomes `m` with no cut; the bytes come back as they were. -/
theorem wp_osClearCut (e : Expr) (Φ : val → IProp GF) (h : toVal e = none) (i : Ino) (m : OsMeta)
    (xs : List ByteG) (hl : xs.length = m.size) (hd : ∀ y ∈ xs, y = durB y.1)
    (hdur : m.dhi ≤ m.dlo) :
    osMeta (L := L) i (DFrac.own 1) m ∗ osBytes (L := L) i 0 (DFrac.own 1) xs ∗
      (osMeta (L := L) i (DFrac.own 1) { m with cut := none } -∗
        osBytes (L := L) i 0 (DFrac.own 1) xs -∗ WP e @ s; E {{ Φ }}) ⊢
      WP e @ s; E {{ Φ }} := by
  iintro ⟨Hm, Hb, Hk⟩
  iapply wp_ext_acc (X := fsExt) e Φ h
  iintro %σ %g Hl Hg
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof⟩
  unfold osMeta osBytes
  icases gAuth_lookup _ _ _ _ _ _ $$ HAm Hm with %Hml
  icases tokRes_meta_whole _ $$ Htok Hm with %hnt
  icases bytesG_lookup _ i 0 _ xs Γb $$ HAb Hb with %hbs
  have hb : ∀ b x, Γb !! (i, b) = some x → x = durB x.1 := by
    intro b x hx
    obtain ⟨f1, hf1, hb1, -⟩ := Hwc.2.bytes i b x hx
    obtain ⟨f, hf, hmo⟩ := Hwc.2.meta_some i m Hml
    simp only [OsState.file, hf, Option.some.injEq] at hf1; subst hf1
    have hbx : b < xs.length := by rw [hl, hmo.size]; exact hb1
    have h1 := hbs b hbx
    rw [Nat.zero_add, hx, Option.some.injEq] at h1
    subst h1
    exact hd _ (List.getElem_mem hbx)
  imod gAuth_update _ _ Γm i m { m with cut := none } $$ HAm Hm with ⟨HAm, Hm⟩
  ihave Hwp := Hk $$ Hm Hb
  imodintro
  iframe Hg Hwp
  iapply (os_local_ctx_eq σ).mpr
  isplitl []
  · ipureintro; first | exact HenvL | (rw [fsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (‹FsStepV _ _ _ _ _ _ _ _ _›).1]; exact HenvL)
  unfold osCtx osCtxF
  iframe Hns Hof
  iexists Γb, _, Γf, Γt
  iframe
  ipureintro; exact ⟨Hwc.1, osCoh_clearCut Hwc.2 Hml hnt hdur hb⟩

/-- **`wp_osFsync2` clearing the file's cut** (the cut cleared in the sync's own step, so that the
bytes need be held only for it): with the whole of the file's `OsMeta`, two runs of its bytes, whole,
and runs `rs` of bytes known durable (each `durB`, at any fraction), which together hold **every**
byte below the size. After the sync every byte resource of the file is `durB` and none below the size
is short of durable, so the cut can go (`osCoh_clearCut`'s argument): on success the `OsMeta` is
`m.synced` with no cut, the two runs `durB`; on failure, which is never `EINTR`, nothing changes. -/
theorem wp_osFsync2C (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (lo : Nat) (xs : List ByteG)
    (lo2 : Nat) (ys : List ByteG)
    (rs : List (Nat × DFrac × List ByteG)) (hdur : ∀ r ∈ rs, ∀ y ∈ r.2.2, y = durB y.1)
    (hall : ∀ b, b < m.size →
      (lo ≤ b ∧ b < lo + xs.length) ∨ (lo2 ≤ b ∧ b < lo2 + ys.length) ∨
        ∃ r ∈ rs, r.1 ≤ b ∧ b < r.1 + r.2.2.length)
    (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) m -∗
      osBytes (L := L) d.ino lo (DFrac.own 1) xs -∗ osBytes (L := L) d.ino lo2 (DFrac.own 1) ys -∗
      ([∗list] r ∈ rs, osBytes (L := L) d.ino r.1 r.2.1 r.2.2) -∗
      (∀ e : w64,
        ((⌜e = 0⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) { m.synced with cut := none } ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) (xs.map (fun x => durB x.1)) ∗
            osBytes (L := L) d.ino lo2 (DFrac.own 1) (ys.map (fun x => durB x.1))) ∨
         (⌜e ≠ 0 ∧ e ≠ EINTR⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) xs ∗ osBytes (L := L) d.ino lo2 (DFrac.own 1) ys)) -∗
        osFd (L := L) fd dq d -∗ ([∗list] r ∈ rs, osBytes (L := L) d.ino r.1 r.2.1 r.2.2) -∗
        Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd Hm Hbs Hys Hrs HΦ
  iapply wp_os_step "Fsync" _ Φ (by simp) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  unfold osFd osMeta osBytes
  icases bytesG_lookup _ d.ino lo _ xs Γb $$ HAb Hbs with %Hbl
  icases bytesG_lookup _ d.ino lo2 _ ys Γb $$ HAb Hys with %Hbl2
  icases bytesG_lookup_runs _ d.ino Γb rs $$ HAb Hrs with %Hrl
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  icases gAuth_lookup _ _ _ _ _ _ $$ HAm Hm with %Hml
  icases tokRes_meta_whole _ $$ Htok Hm with %Hnt
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  have hfd : st.proc.fds !! fd = some d := hcoh.fds ▸ Hfdl
  obtain ⟨f, hf, hmo⟩ := coh_meta hcoh Hml
  have hni := noInfl_of_noTok hcoh Hnt
  have hnoI : ∀ b, ¬ InflightAt st d.ino b := by
    rintro b ⟨t, c, ht, hcp, -⟩; exact hni t c ht hcp
  let f' := f.synced (InflightAt st d.ino ·)
  have hszf := hwf.sizes d.ino f hf
  have hwfS0 : OsWf (st.setFile d.ino f') :=
    osWf_setFile' hwf hf (OsFile.sizes_synced (hwf.sizes d.ino f hf)) (fun b p hp => by
      simp only [f', OsFile.synced, if_neg (hnoI b), List.mem_singleton] at hp; subst hp; simp)
  have hcvS0 : cellView (st.setFile d.ino f') = cellView st :=
    cellView_congr hwf hwfS0 rfl (fun q => by
      rw [file_setFile]; split
      · subst_vars; rw [hf]; simp [f', synced_contents]
      · rfl) rfl
  -- the step also commits the file's creation (`commitCreated`), which leaves the files alone
  have hcc := filesSame_commitCreated (st.setFile d.ino (f.synced (InflightAt st d.ino ·))) d.ino
  have hwfS : OsWf ((st.setFile d.ino (f.synced (InflightAt st d.ino ·))).commitCreated d.ino) :=
    osWf_filesSame hcc hwfS0
  have hcvS : cellView ((st.setFile d.ino (f.synced (InflightAt st d.ino ·))).commitCreated d.ino) =
      cellView st :=
    (cellView_filesSame hcc hwfS0).trans hcvS0
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, h, _, ⟨fd, d, f, rfl, hfd, hf, .inl ⟨rfl, rfl⟩⟩, mapsFresh_same rfl,
      heapRendered_same hwfS rfl hcvS Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hfr, Hr⟩ := Hst
  simp only [IsFsStep] at Hst
  obtain ⟨fd', d', f'', hv, hfd', hf', hres⟩ := Hst
  cases go.intoVal_inj hv
  simp only [FdOpen, hfd, Option.some.injEq] at hfd'; subst hfd'
  rw [hf] at hf'; cases hf'
  rcases hres with ⟨rfl, rfl⟩ | ⟨e, he, hEINTR, rfl, rfl⟩
  · -- success
    imod gAuth_update _ _ _ _ _ { m.synced with cut := none } $$ HAm Hm with ⟨HAm, Hm⟩
    imod bytesG_update _ d.ino lo xs (xs.map (fun x => durB x.1)) Γb (by simp) $$ [HAb Hbs]
      with ⟨HAb, Hbs⟩
    · iframe
    imod bytesG_update _ d.ino lo2 ys (ys.map (fun x => durB x.1)) _ (by simp) $$ [HAb Hys]
      with ⟨HAb, Hys⟩
    · iframe
    imod cells_same hwf hwfS Hr Hfr rfl hcvS $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
    · iframe
    imodintro
    iexists _, _, Γf, Γt
    iframe
    isplitr
    · ipureintro
      refine ⟨hwfS, osCoh_filesSame hcc ?_⟩
      refine osCoh_setFile hcoh hf Hnt _ { m.synced with cut := none } _ rfl rfl ?_ ?_ ?_ ?_ (Nat.le_refl _)
        (fun c hc => by simp at hc)
      · refine ⟨by simp [OsMeta.synced, hmo.size, f', synced_size],
          by simp [OsMeta.synced, f', OsFile.synced, hmo.size],
          by simp [OsMeta.synced, f', OsFile.synced, hmo.size], hmo.maps,
          fun t c ht hc => absurd hc (hni t c ht), ?_, ?_, ?_, ?_,
          ?_,
          fun b hb => by
            simp only [f', synced_size] at hb
            simp only [f', OsFile.synced, if_neg (hnoI b)]
            exact diskByte_past hb, OsFile.xs_synced hmo.size⟩
        rotate_right
        · intro z hz b hb
          simp only [OsMeta.synced, Option.some.injEq] at hz; subst hz
          have hsz := hmo.size
          simp only [f', OsFile.synced, if_neg (hnoI b)]
          by_cases hpb : pageEnd m.size ≤ b
          · rw [diskByte_past (by rw [← hsz]; exact hpb)]
          · unfold OsMeta.syncZ at hb
            split at hb
            · unfold diskByte; split
              · exact hmo.cz b (by omega) (by omega)
              · rfl
            · omega
        · intro b _ _; exact synced_cand f _ b (hnoI b)
        · intro z hz
          simp only [OsMeta.synced, Option.some.injEq] at hz; subst hz
          have hsz := hmo.size
          refine ⟨by have := m.size_le_syncZ; simp only [synced_size]; omega, fun b hb => ?_⟩
          rw [synced_cand f _ b (hnoI b)]
          simp only [f', OsFile.synced, if_neg (hnoI b)]
          by_cases hpb : pageEnd m.size ≤ b
          · rw [diskByte_past (by rw [← hsz]; exact hpb)]
          · unfold OsMeta.syncZ at hb
            split at hb
            · rename_i hcz
              have h0 : diskByte f.cache f.size b = 0 := by
                unfold diskByte; split
                · exact hmo.cz b (by omega) (by omega)
                · rfl
              rw [h0]
            · omega
        · intro b c _ hc; simp [OsMeta.synced] at hc
        · intro b hb hbz
          have hsz := hmo.size
          simp only [f', OsFile.synced, if_neg (hnoI b)]
          simp only [OsMeta.synced] at hbz
          unfold diskByte; split
          · exact hmo.cz b (by simp only [f', synced_size] at hb; omega) hbz
          · rfl
      · intro b x hx
        rw [lookup_insertBytes] at hx
        split at hx
        · rename_i hr
          obtain ⟨-, h1, h2⟩ := hr
          have hk : b - lo2 < ys.length := by simp at h2; omega
          rw [List.getElem?_map, List.getElem?_eq_getElem hk] at hx
          simp only [Option.map_some, Option.some.injEq] at hx; subst hx
          obtain ⟨f1, hf1, hb, hx1, -, -⟩ := hcoh.bytes _ _ _ (Hbl2 (b - lo2) hk)
          rw [hf] at hf1; cases hf1
          rw [show lo2 + (b - lo2) = b by omega] at hb hx1
          refine ⟨hb, by rw [synced_cache_lt f _ b hb]; exact hx1, ⟨0, by simp⟩, ?_⟩
          rw [synced_cand f _ b (hnoI b), synced_cache_lt f _ b hb, ← hx1]
          exact CandRel.dur _ _
        · rw [lookup_insertBytes] at hx
          split at hx
          · rename_i hr
            obtain ⟨-, h1, h2⟩ := hr
            have hk : b - lo < xs.length := by simp at h2; omega
            rw [List.getElem?_map, List.getElem?_eq_getElem hk] at hx
            simp only [Option.map_some, Option.some.injEq] at hx; subst hx
            obtain ⟨f1, hf1, hb, hx1, -, -⟩ := hcoh.bytes _ _ _ (Hbl (b - lo) hk)
            rw [hf] at hf1; cases hf1
            rw [show lo + (b - lo) = b by omega] at hb hx1
            refine ⟨hb, by rw [synced_cache_lt f _ b hb]; exact hx1, ⟨0, by simp⟩, ?_⟩
            rw [synced_cand f _ b (hnoI b), synced_cache_lt f _ b hb, ← hx1]
            exact CandRel.dur _ _
          · obtain ⟨f1, hf1, hb, hx1, hmem, -⟩ := hcoh.bytes _ _ _ hx
            rw [hf] at hf1; cases hf1
            refine ⟨hb, by rw [synced_cache_lt f _ b hb]; exact hx1, hmem, ?_⟩
            rw [synced_cand f _ b (hnoI b), synced_cache_lt f _ b hb, ← hx1]
            show CandRel none x.2 [(x.1, 0)]
            rename_i hn2 hn
            rcases hall b (by rw [hmo.size]; exact hb) with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ |
                ⟨r, hr, hr1, hr2⟩
            · exact absurd ⟨rfl, by omega, by simp; omega⟩ hn
            · exact absurd ⟨rfl, by omega, by simp; omega⟩ hn2
            · have hy := Hrl r hr (b - r.1) (by omega)
              rw [show r.1 + (b - r.1) = b by omega, hx] at hy
              have hd := hdur r hr _ (List.getElem_mem (show b - r.1 < r.2.2.length by omega))
              rw [← Option.some.inj hy] at hd
              have h2 : x.2 = [(x.1, 0)] := congrArg Prod.snd hd
              rw [h2]; exact CandRel.dur _ _
      · intro b hb
        rw [lookup_insertBytes]; split
        · rename_i hr; rw [List.getElem?_eq_getElem (by simp at hr ⊢; omega)]; rfl
        · rw [lookup_insertBytes]; split
          · rename_i hr; rw [List.getElem?_eq_getElem (by simp at hr ⊢; omega)]; rfl
          · exact hcoh.bytes_full _ f b hf hb
      · intro q b hq
        rw [lookup_insertBytes, if_neg (fun h => hq h.1), lookup_insertBytes, if_neg (fun h => hq h.1)]
    iapply wp_value'
    iapply HΦ $$ [Hm Hbs Hys] Hfd Hrs
    ileft; iframe; ipureintro; rfl
  · -- failure: nothing changes
    imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
    · iframe
    imodintro
    iexists Γb, Γm, Γf, Γt
    iframe
    isplitr
    · ipureintro; exact ⟨hwf, hcoh⟩
    iapply wp_value'
    iapply HΦ $$ [Hm Hbs Hys] Hfd Hrs
    iright; iframe; ipureintro; exact ⟨he, hEINTR⟩

/-- **`fsync(fd)` (and `fdatasync`) with every byte of the file, clearing its cut** (`wp_osFsyncD`
whose post also clears the cut, as `wp_osClearCut` would after it, in the same step): with the whole
of the file's `OsMeta`, one run of its bytes, whole, and runs `rs` of bytes known durable (each
`durB`, at any fraction), which together hold every byte below the size. On success the `OsMeta` is
`m.synced` with no cut and the run comes back `durB`; on failure, which is never `EINTR`, nothing
changes. -/
theorem wp_osFsyncDC (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (lo : Nat) (xs : List ByteG)
    (rs : List (Nat × DFrac × List ByteG)) (hdur : ∀ r ∈ rs, ∀ y ∈ r.2.2, y = durB y.1)
    (hall : ∀ b, b < m.size →
      (lo ≤ b ∧ b < lo + xs.length) ∨ ∃ r ∈ rs, r.1 ≤ b ∧ b < r.1 + r.2.2.length)
    (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) m -∗
      osBytes (L := L) d.ino lo (DFrac.own 1) xs -∗
      ([∗list] r ∈ rs, osBytes (L := L) d.ino r.1 r.2.1 r.2.2) -∗
      (∀ e : w64,
        ((⌜e = 0⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) { m.synced with cut := none } ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) (xs.map (fun x => durB x.1))) ∨
         (⌜e ≠ 0 ∧ e ≠ EINTR⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) xs)) -∗
        osFd (L := L) fd dq d -∗ ([∗list] r ∈ rs, osBytes (L := L) d.ino r.1 r.2.1 r.2.2) -∗
        Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd Hm Hbs Hrs HΦ
  iapply wp_osFsync2C fd dq d m lo xs 0 [] rs hdur
    (fun b h1 => (hall b h1).elim .inl (fun h => .inr (.inr h))) hE Φ
    $$ Hinv Hfd Hm Hbs [] Hrs
  · unfold osBytes; iapply (bytesG_nil _ _ _ _).2; iempintro
  iintro %e Hr Hfd Hrs
  iapply HΦ $$ [Hr] Hfd Hrs
  icases Hr with (⟨%he, Hm, Hb, -⟩ | ⟨%he, Hm, Hb, -⟩)
  · ileft; iframe; ipureintro; exact he
  · iright; iframe; ipureintro; exact he

/-- Bytes each `durB` are their values, each made `durB`. -/
theorem durB_map_fst {xs : List ByteG} (h : ∀ y ∈ xs, y = durB y.1) :
    xs = (xs.map Prod.fst).map durB := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- **Bytes of a file with no cut and none short of durable are durable** (the converse of
`osCoh_clearCut`'s premise), learned before a step of a non-value `e`: with any fraction of the
file's `OsMeta` `m`, with no cut (`m.cut = none`: the byte resources' candidates are the state's,
`CandRel none`) and no byte below the size short of durable (`m.dhi ≤ m.dlo`: `MetaOk.dur` makes
each the page-cache value alone, stamped 0), every byte of a run held at any fraction is `durB`. -/
theorem wp_osBytesDur (e : Expr) (Φ : val → IProp GF) (h : toVal e = none) (i : Ino) (dqm : DFrac)
    (m : OsMeta) (lo : Nat) (dqb : DFrac) (xs : List ByteG) (hcut : m.cut = none)
    (hdur : m.dhi ≤ m.dlo) :
    osMeta (L := L) i dqm m ∗ osBytes (L := L) i lo dqb xs ∗
      (⌜∀ y ∈ xs, y = durB y.1⌝ -∗ osMeta (L := L) i dqm m -∗
        osBytes (L := L) i lo dqb xs -∗ WP e @ s; E {{ Φ }}) ⊢
      WP e @ s; E {{ Φ }} := by
  iintro ⟨Hm, Hb, Hk⟩
  iapply wp_ext_acc (X := fsExt) e Φ h
  iintro %σ %g Hl Hg
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof⟩
  unfold osMeta osBytes
  icases gAuth_lookup _ _ _ _ _ _ $$ HAm Hm with %Hml
  icases bytesG_lookup _ i lo _ xs Γb $$ HAb Hb with %hbs
  have hd : ∀ y ∈ xs, y = durB y.1 := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    obtain ⟨f, hf, hmo⟩ := Hwc.2.meta_some i m Hml
    obtain ⟨f1, hf1, hb1, hx1, -, hrel⟩ := Hwc.2.bytes i (lo + k) xs[k] (hbs k hk)
    simp only [OsState.file, hf, Option.some.injEq] at hf1; subst hf1
    have hc : cutOf Γm i = none := by simp [cutOf, Hml, hcut]
    rw [hc] at hrel
    have h2 : xs[k].2 = [(xs[k].1, 0)] := by
      simp only [CandRel] at hrel
      rw [← hrel, hmo.dur (lo + k) hb1 (by omega), hx1]
    exact Prod.ext rfl h2
  ihave Hwp := Hk $$ %hd Hm Hb
  imodintro
  iframe Hg Hwp
  iapply (os_local_ctx_eq σ).mpr
  isplitl []
  · ipureintro; first | exact HenvL | (rw [fsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (‹FsStepV _ _ _ _ _ _ _ _ _›).1]; exact HenvL)
  unfold osCtx osCtxF
  iframe Hns Hof
  iexists Γb, Γm, Γf, Γt
  iframe
  ipureintro; exact Hwc

end specs

end Fs
end Perennial
