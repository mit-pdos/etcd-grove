/-
WP specs of the Linux file extension's data operations (`Impl.lean`): `FdKind` and `FdWritable` of a
file's fd, `fstat`, `pread`, `fsync`, `mmap`, `munmap`, loads of mapped cells. `pwrite` is in
`Write.lean`, `ftruncate` in `Truncate.lean`/`TruncateShrink.lean`, `fallocate` in `Falloc.lean`, `close`
and the locks in `Locks.lean`; the resources and the step lemma in `World.lean`. Untrusted.

**Resources** (`World.lean`): `osByte i b dq (x, c)`, `osBytes i off dq xs`, `osMeta i dq m`,
`osFd fd dq d`, `osInv`; a mapped cell's other half is the client's, an ordinary heap points-to.
-/
module

public import GooseLang.Ext.Fs.World
public import GooseLang.Ext.Fs.Bridge

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode
open goose_heap

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext]
  [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}
attribute [local instance] Classical.propDecidable
theorem osWf_fds {st : OsState} (hwf : OsWf st) (X : GMap w64 OsFd)
    (hX : ∀ fd d, X !! fd = some d → ∃ f, st.file d.ino = some f) :
    OsWf (st.setProc { st.proc with fds := X }) :=
  { hwf with fds := hX }

theorem MetaOk.fds {st : OsState} {p : Ino} {m : OsMeta} {f : OsFile} (X : GMap w64 OsFd)
    (h : MetaOk st p m f) : MetaOk (st.setProc { st.proc with fds := X }) p m f :=
  ⟨h.size, h.lo, h.hi, h.maps, h.targets, h.dur, h.zf, h.tail, h.cz, h.zc, h.ce, h.xs⟩

theorem osCoh_fds {st : OsState} {Γb Γm Γf Γt} (hcoh : OsCoh st Γb Γm Γf Γt) (X : GMap w64 OsFd) :
    OsCoh (st.setProc { st.proc with fds := X }) Γb Γm X Γt :=
  { hcoh with
    fds := rfl
    meta_some := fun p m h => by
      obtain ⟨f, hf, hm⟩ := hcoh.meta_some p m h; exact ⟨f, hf, hm.fds X⟩ }

/-- `close(fd)`'s state (`IsFsStep`'s `"Close"`): the fd gone, the mappings' descriptions closed. -/
abbrev OsState.closeFd (st : OsState) (fd : w64) (d : OsFd) : OsState :=
  st.setProc { st.proc with
    fds := GMap.delete fd st.proc.fds,
    mapDesc := GMap.fmap (MapDesc.close fd d) st.proc.mapDesc }

theorem osWf_closeFd {st : OsState} (hwf : OsWf st) (fd : w64) (d : OsFd) : OsWf (st.closeFd fd d) :=
  { hwf with fds := fun fd' d' h => hwf.fds fd' d' (by
      change (GMap.delete fd st.proc.fds) !! fd' = some d' at h
      rw [GMap.lookup_delete_iff] at h; split at h
      · cases h
      · exact h) }

theorem MetaOk.closeFd {st : OsState} {p : Ino} {m : OsMeta} {f : OsFile} (fd : w64) (d : OsFd)
    (h : MetaOk st p m f) : MetaOk (st.closeFd fd d) p m f :=
  ⟨h.size, h.lo, h.hi, h.maps, h.targets, h.dur, h.zf, h.tail, h.cz, h.zc, h.ce, h.xs⟩

theorem osCoh_closeFd {st : OsState} {Γb Γm Γf Γt} (hcoh : OsCoh st Γb Γm Γf Γt) (fd : w64) (d : OsFd) :
    OsCoh (st.closeFd fd d) Γb Γm (GMap.delete fd st.proc.fds) Γt :=
  { hcoh with
    fds := rfl
    meta_some := fun p m h => by
      obtain ⟨f, hf, hm⟩ := hcoh.meta_some p m h; exact ⟨f, hf, hm.closeFd fd d⟩ }

/-- A read that returns all it reached: a successful outcome. -/
theorem full_read (r : List w8) : ∃ k, k ≤ r.length ∧ (0 < k ∨ r = []) ∧
    osRes (#r) 0 = osRes (#(r.take k)) 0 := by
  refine ⟨r.length, Nat.le_refl _, ?_, by rw [List.take_length]⟩
  cases r with
  | nil => exact .inr rfl
  | cons a r => exact .inl (by simp)

theorem readSees_exists {st : OsState} {p : Ino} {f : OsFile} (hf : st.file p = some f)
    (off n : Nat) : ReadSees st p off n ((f.contents.drop off).take n) := by
  refine ⟨⟨st.size p, Or.inl rfl, ?_⟩, fun i hi _ => ?_⟩
  · rw [size_of_file hf]; simp [contents_length]
  · simp only [hf, Option.map_some, Option.bind_some]
    simp only [List.getElem_take, List.getElem_drop]
    exact List.getElem?_eq_getElem _

/-- The bytes a client holds are the file's, and under no change in flight. -/
theorem osBytes_lookup {st : OsState} {Γb Γm Γf Γt} (hcoh : OsCoh st Γb Γm Γf Γt) (p : Ino)
    (off : Nat) (dq : DFrac) (xs : List (ByteG)) :
    ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γb Γb -∗ tokRes (gooseOsGS (L := L)) Γt -∗
      osBytes (L := L) p off dq xs -∗
      ⌜∀ k (hk : k < xs.length), ∃ f, st.file p = some f ∧ f.contents[off + k]? = some xs[k].1 ∧
        ¬ InflightAt st p (off + k)⌝ := by
  iintro HAb Htok Hbs
  iapply pure_forall.2; iintro %k
  iapply pure_forall.2; iintro %hk
  unfold osBytes bytesG
  icases BigSepL.bigSepL_lookup (Φ := fun k (x : ByteG) =>
    gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γb (p, off + k) dq x)
    (List.getElem?_eq_getElem hk) $$ Hbs with Hb
  icases gAuth_lookup _ _ _ _ _ _ $$ HAb Hb with %Hx
  icases tokRes_byte_free _ hcoh Hx $$ Htok Hb with %Hn
  obtain ⟨f, hf, hb, hx, -⟩ := hcoh.bytes p (off + k) _ Hx
  ipureintro; exact ⟨f, hf, by rw [contents_getElem?_of_lt hb, hx], Hn⟩

theorem coh_meta {st : OsState} {Γb Γm Γf Γt} (hcoh : OsCoh st Γb Γm Γf Γt) {p : Ino}
    {m : OsMeta} (h : Γm !! p = some m) :
    ∃ f, st.file p = some f ∧ MetaOk st p m f := by
  obtain ⟨f, hf, hm⟩ := hcoh.meta_some p m h
  exact ⟨f, hf, hm⟩

/-- **No file is larger than `maxBytes`** (the model's bound, `Impl.lean`: ext4's `s_maxbytes` on C;
the invariant `OsWf.sizes`): before any step of a non-value `e`, an update that reaches an `OsMeta`
(opening invariants, mask `E`) learns that its size is at most `maxBytes`, and gives it back. -/
theorem wp_osMeta_sizeU (e : Expr) (Φ : val → IProp GF) (h : toVal e = none) :
    (|={E}=> ∃ (i : Ino) (dq : DFrac) (m : OsMeta), osMeta (L := L) i dq m ∗
      (⌜m.size ≤ maxBytes⌝ -∗ osMeta (L := L) i dq m ={E}=∗ WP e @ s; E {{ Φ }})) ⊢
      WP e @ s; E {{ Φ }} := by
  iintro H
  iapply wp_ext_acc (X := fsExt) e Φ h
  iintro %σ %g Hl Hg
  imod H with ⟨%i, %dq, %m, Hm, Hk⟩
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF osMeta
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof⟩
  icases gAuth_lookup _ _ _ _ _ _ $$ HAm Hm with %Hml
  obtain ⟨f, hf, hmo⟩ := coh_meta Hwc.2 Hml
  have hsz : m.size ≤ maxBytes := by rw [hmo.size]; exact (Hwc.1.sizes i f hf).2 _ (Hwc.1.sizes i f hf).1
  imod Hk $$ %hsz Hm with Hwp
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

/-- `wp_osMeta_sizeU` for an `OsMeta` at hand: `m.size ≤ maxBytes` before any step. -/
theorem wp_osMeta_size (e : Expr) (Φ : val → IProp GF) (h : toVal e = none) (i : Ino) (dq : DFrac)
    (m : OsMeta) :
    ⊢ osMeta (L := L) i dq m -∗
      (⌜m.size ≤ maxBytes⌝ -∗ osMeta (L := L) i dq m -∗ WP e @ s; E {{ Φ }}) -∗
      WP e @ s; E {{ Φ }} := by
  iintro Hm Hk
  iapply wp_osMeta_sizeU e Φ h
  imodintro
  iexists i, dq, m
  iframe Hm
  iintro %hsz Hm
  imodintro
  iapply Hk $$ %hsz Hm

/-- A size `fstat` may see is past every byte below the size that no change in flight may change. -/
theorem statSees_gt {st : OsState} {Γb Γm Γf Γt} (hcoh : OsCoh st Γb Γm Γf Γt) {i : Ino}
    {f : OsFile} {b sz : Nat} (hf : st.file i = some f) (hb : b < f.size)
    (hn : ¬ InflightAt st i b) (hs : StatSees st i sz) : b < sz := by
  rcases hs with rfl | ⟨t, c, ht, hci, hlo, -⟩
  · rw [size_of_file hf]; exact hb
  · obtain ⟨ti, hti, his⟩ := coh_tok hcoh ht
    obtain ⟨hino, -, hclo, hchi, htg, -⟩ := his
    obtain ⟨f1, hf1, hsz, -, -⟩ := hcoh.tok_file t ti hti
    rw [← hino, hci, hf] at hf1; cases hf1
    rw [size_of_file hf] at hlo
    have hnr : ¬ (c.lo ≤ b ∧ b < c.hi) := fun ⟨h1, h2⟩ =>
      hn ⟨t, c, ht, hci, by simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]; omega⟩
    rw [hclo, hchi] at hnr; rw [htg] at hlo
    unfold TokInfo.lo TokInfo.hi at hnr; unfold TokInfo.target at hlo
    cases hkk : ti.kind with
    | write off data => simp only [hkk] at hnr hlo; omega
    | truncate sz' => have := le_pageEnd (max ti.m0.size sz'); simp only [hkk] at hnr hlo; omega
    | falloc sz' => simp only [hkk] at hnr hlo; omega

/-- `FdKind(fd)` of a file's fd: `0`. -/
theorem wp_osFdKind (fd : w64) (dq : DFrac) (d : OsFd) (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗
      (osFd (L := L) fd dq d -∗ Φ (#(0 : w64))) -∗
      WP (ExternalOp fsExt.name "FdKind" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd HΦ
  iapply wp_os_step "FdKind" _ Φ (by simp [val.isPanic]) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  unfold osFd
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  have hfd : st.proc.fds !! fd = some d := hcoh.fds ▸ Hfdl
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, h, st, ⟨fd, rfl, rfl, .inl ⟨⟨d, hfd⟩, rfl⟩⟩, mapsFresh_same rfl,
      heapRendered_same hwf rfl rfl Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hfr, Hr⟩ := Hst
  simp only [IsFsStep] at Hst
  obtain ⟨fd', hv, rfl, hres⟩ := Hst
  cases go.intoVal_inj hv
  rcases hres with ⟨-, rfl⟩ | ⟨hn, -, -⟩ | ⟨hn, -⟩
  · imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
    · iframe
    imodintro
    iexists Γb, Γm, Γf, Γt
    iframe
    isplitr
    · ipureintro; exact ⟨hwf, hcoh⟩
    iapply wp_value'
    iapply HΦ $$ Hfd
  · rw [hfd] at hn; cases hn
  · rw [hfd] at hn; cases hn

/-- `FdWritable(fd)` of a file's fd: `1` if it has write access, `0` if not. -/
theorem wp_osFdWritable (fd : w64) (dq : DFrac) (d : OsFd) (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗
      (osFd (L := L) fd dq d -∗ Φ (#(if d.writable then (1 : w64) else 0))) -∗
      WP (ExternalOp fsExt.name "FdWritable" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd HΦ
  iapply wp_os_step "FdWritable" _ Φ (by simp [val.isPanic]) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  unfold osFd
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  have hfd : st.proc.fds !! fd = some d := hcoh.fds ▸ Hfdl
  imodintro
  isplitr
  · ipureintro
    by_cases hw : d.writable = true
    · exact ⟨_, h, st, ⟨fd, rfl, rfl, .inl ⟨⟨d, hfd, hw⟩, rfl⟩⟩, mapsFresh_same rfl,
        heapRendered_same hwf rfl rfl Hag⟩
    · exact ⟨_, h, st, ⟨fd, rfl, rfl, .inr ⟨fun ⟨d', hd', hw'⟩ => by
          rw [hfd] at hd'; cases hd'; exact hw hw', rfl⟩⟩, mapsFresh_same rfl,
        heapRendered_same hwf rfl rfl Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hfr, Hr⟩ := Hst
  simp only [IsFsStep] at Hst
  obtain ⟨fd', hv, rfl, hres⟩ := Hst
  cases go.intoVal_inj hv
  have he : e' = Val (#(if d.writable then (1 : w64) else 0)) := by
    rcases hres with ⟨⟨d', hd', hw'⟩, rfl⟩ | ⟨hn, rfl⟩
    · rw [hfd] at hd'; cases hd'; simp [hw']
    · have hw : d.writable = false := by
        cases hw : d.writable
        · rfl
        · exact absurd ⟨d, hfd, hw⟩ hn
      simp [hw]
  subst he
  imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
  · iframe
  imodintro
  iexists Γb, Γm, Γf, Γt
  iframe
  isplitr
  · ipureintro; exact ⟨hwf, hcoh⟩
  iapply wp_value'
  iapply HΦ $$ Hfd

/-- `FdWritable(fd)` of any fd, owning nothing: `0` or `1`, nothing changed. -/
theorem wp_osFdWritableAny (fd : w64) (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ (∀ w : w64, ⌜w = 0 ∨ w = 1⌝ -∗ Φ (#w)) -∗
      WP (ExternalOp fsExt.name "FdWritable" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv HΦ
  iapply wp_os_step "FdWritable" _ Φ (by simp [val.isPanic]) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  imodintro
  isplitr
  · ipureintro
    by_cases hw : ∃ d, st.proc.fds !! fd = some d ∧ d.writable = true
    · exact ⟨_, h, st, ⟨fd, rfl, rfl, .inl ⟨hw, rfl⟩⟩, mapsFresh_same rfl,
        heapRendered_same hwf rfl rfl Hag⟩
    · exact ⟨_, h, st, ⟨fd, rfl, rfl, .inr ⟨hw, rfl⟩⟩, mapsFresh_same rfl,
        heapRendered_same hwf rfl rfl Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hfr, Hr⟩ := Hst
  simp only [IsFsStep] at Hst
  obtain ⟨fd', hv, rfl, hres⟩ := Hst
  cases go.intoVal_inj hv
  obtain ⟨w, hw01, rfl⟩ : ∃ w : w64, (w = 0 ∨ w = 1) ∧ e' = Val (#w) := by
    rcases hres with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨1, .inr rfl, rfl⟩
    · exact ⟨0, .inl rfl, rfl⟩
  imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
  · iframe
  imodintro
  iexists Γb, Γm, Γf, Γt
  iframe
  isplitr
  · ipureintro; exact ⟨hwf, hcoh⟩
  iapply wp_value'
  iapply HΦ $$ %w %hw01

/-- `Getenv(k)`: the value of `k` in the environment the program was launched with (`fsEnv k`, the
generation's, which is the state's: `OsState.env`, which no step changes). -/
theorem wp_osGetenv (k : GoString) (Φ : val → IProp GF) :
    ⊢ Φ (#(fsEnv (L := L) k)) -∗
      WP (ExternalOp fsExt.name "Getenv" (Val (#k))) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_extStep "Getenv" (#k) Φ (by simp [val.isPanic])
  iintro %h %σ %g Hheap Hl -
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof, Hlk⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ E from Std.LawfulSet.empty_subset)
  iintro Hclose
  isplitr
  · ipureintro
    exact FsSemOk.step_ex _ _ _ _ g _ _ _ ()
      (fun _ _ _ _ _ h1 h2 => mapsTo_unique Hwc.1 h1 h2)
      (.inr (.inr ⟨rfl, k, rfl, rfl, rfl, rfl⟩))
  inext
  iintro %e' %h' %σ' %g' %Hst -
  have Hst := FsSemOk.step_sub _ _ _ _ _ _ _ _ _ Hst
  rcases Hst with ⟨Hst, -, -⟩ | ⟨hM, -⟩ | ⟨-, k', hv, rfl, rfl, rfl⟩
  · simp [IsFsStep] at Hst
  · exact absurd hM (by decide)
  cases go.intoVal_inj hv
  imod Hclose
  imodintro
  iframe Hheap
  isplitl [HAb HAm HAf HAt Htok Hv Hns Hof Hlk]
  · iapply (os_local_ctx_eq σ').mpr
    isplitl []
    · ipureintro; exact HenvL
    unfold osCtx osCtxF
    iframe Hns Hof Hlk
    iexists Γb, Γm, Γf, Γt
    iframe
    ipureintro; exact Hwc
  isplitl []
  · have : (ExtInterp.globalCtx (E := fsExt) (extGlobalGS fsExt) g' : IProp GF) = iprop(True) := rfl
    rw [this]; itrivial
  iapply wp_value'
  have hk : fsEnv (L := L) k = σ'.env k := congrFun HenvL k
  rw [← hk]
  iexact HΦ

/-- `fstat(fd)`'s size, with a fraction of the file's `OsMeta`: its size, or an errno. -/
theorem wp_osFstat (fd : w64) (dq dqm : DFrac) (d : OsFd) (m : OsMeta) (hE : ↑osN ⊆ E)
    (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino dqm (m) -∗
      (∀ sz : w64, ∀ e : w64, ⌜e = 0 ∧ sz = (W64 m.size) ∨ e ≠ 0 ∧ sz = 0⌝ -∗
        osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino dqm (m) -∗ Φ (PairV (#sz) (#e))) -∗
      WP (ExternalOp fsExt.name "Fstat" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd Hm HΦ
  iapply wp_os_step "Fstat" _ Φ (by simp) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  unfold osFd osMeta
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  icases gAuth_lookup _ _ _ _ _ _ $$ HAm Hm with %Hml
  icases tokRes_meta_whole _ $$ Htok Hm with %Hq
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  have hfd : st.proc.fds !! fd = some d := hcoh.fds ▸ Hfdl
  obtain ⟨f, hf, hmo⟩ := coh_meta hcoh Hml
  have hnr := noInfl_of_noTok hcoh Hq
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, h, st, ⟨fd, d, st.size d.ino, rfl, hfd, Or.inl rfl, rfl, Or.inl rfl⟩,
      mapsFresh_same rfl, heapRendered_same hwf rfl rfl Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hfr, Hr⟩ := Hst
  simp only [IsFsStep] at Hst
  obtain ⟨fd', d', sz, hv, hfd', hss, rfl, hres⟩ := Hst
  cases go.intoVal_inj hv
  simp only [FdOpen, hfd, Option.some.injEq] at hfd'; subst hfd'
  have hsz := statSees_eq hnr hss
  rw [size_of_file hf, ← hmo.size] at hsz
  subst hsz
  imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
  · iframe
  imodintro
  iexists Γb, Γm, Γf, Γt
  iframe
  isplitr
  · ipureintro; exact ⟨hwf, hcoh⟩
  rcases hres with rfl | ⟨e, he, rfl⟩
  · iapply wp_value'
    iapply HΦ $$ %_ %_ %(Or.inl ⟨rfl, rfl⟩) Hfd Hm
  · iapply wp_value'
    iapply HΦ $$ %_ %_ %(Or.inr ⟨he, rfl⟩) Hfd Hm

/-- `pread(fd, n, off)` of bytes the client holds (any fractions), with a fraction of the file's
`OsMeta`, so that the size is known: exactly the bytes from `off` up to `n` or the end of the
file; on failure, a prefix of them. -/
theorem wp_osPRead (fd off n : w64) (dq dqm dqb : DFrac) (d : OsFd) (m : OsMeta)
    (xs : List (ByteG)) (hE : ↑osN ⊆ E) (hrd : d.readable = true) (hoff : 0 ≤ off.toInt)
    (hlen : xs.length = min n.toNat (m.size - off.toNat)) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino dqm (m) -∗
      osBytes (L := L) d.ino off.toNat dqb xs -∗
      (∀ r : List w8, ∀ e : w64,
        ⌜∃ k ≤ xs.length, r = (xs.map Prod.fst).take k ∧ (e = 0 → 0 < k ∨ xs = [])⌝ -∗
        osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino dqm (m) -∗
        osBytes (L := L) d.ino off.toNat dqb xs -∗ Φ (PairV (#r) (#e))) -∗
      WP (ExternalOp fsExt.name "PRead" (Val (PairV (#fd) (PairV (#off) (#n))))) @ s; E
        {{ Φ }} := by
  iintro #Hinv Hfd Hm Hbs HΦ
  iapply wp_os_step "PRead" _ Φ (by simp [val.isPanic]) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  icases osBytes_lookup hcoh d.ino off.toNat dqb xs $$ HAb Htok Hbs with %Hbl
  unfold osFd osMeta
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  icases gAuth_lookup _ _ _ _ _ _ $$ HAm Hm with %Hml
  icases tokRes_meta_whole _ $$ Htok Hm with %Hq
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  have hfd : st.proc.fds !! fd = some d := hcoh.fds ▸ Hfdl
  obtain ⟨f, hf, hmo⟩ := coh_meta hcoh Hml
  have hnr := noInfl_of_noTok hcoh Hq
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, h, st, ⟨fd, off, n, d, _, rfl, hfd, hrd, hoff, readSees_exists hf _ _, rfl,
      Or.inl (full_read _)⟩, mapsFresh_same rfl, heapRendered_same hwf rfl rfl Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hfr, Hr⟩ := Hst
  simp only [IsFsStep] at Hst
  obtain ⟨fd', off', n', d', r, hv, hfd', -, -, hrs, rfl, hres⟩ := Hst
  injection hv with h1 h2
  injection h2 with h3 h4
  cases go.intoVal_inj h1; cases go.intoVal_inj h3; cases go.intoVal_inj h4
  simp only [FdOpen, hfd, Option.some.injEq] at hfd'; subst hfd'
  -- the bytes read are the client's
  have hr : r = xs.map Prod.fst := by
    obtain ⟨⟨sz, hss, hrl⟩, hrb⟩ := hrs
    have hsz := statSees_eq hnr hss
    rw [size_of_file hf, ← hmo.size] at hsz
    subst hsz
    apply List.ext_getElem
    · rw [hrl, List.length_map, hlen]
    · intro i h1 h2
      have hi : i < xs.length := by simpa using h2
      obtain ⟨f', hf', hb, hn⟩ := Hbl i hi
      rw [hf] at hf'; cases hf'
      have := hrb i h1 hn
      simp only [hf, Option.map_some, Option.bind_some] at this
      rw [hb] at this
      simp only [List.getElem_map]
      exact (Option.some.inj this).symm
  subst hr
  imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
  · iframe
  imodintro
  iexists Γb, Γm, Γf, Γt
  iframe
  isplitr
  · ipureintro; exact ⟨hwf, hcoh⟩
  rcases hres with ⟨k, hk, hk0, rfl⟩ | ⟨k, e, hk, he, rfl⟩
  · have hp : ∃ k' ≤ xs.length, (xs.map Prod.fst).take k = (xs.map Prod.fst).take k' ∧
        ((0 : w64) = 0 → 0 < k' ∨ xs = []) :=
      ⟨k, by simpa using hk, rfl, fun _ => by
        rcases hk0 with h | h
        · exact .inl h
        · right; simpa using h⟩
    iapply wp_value'
    iapply HΦ $$ %_ %_ %hp Hfd Hm Hbs
  · have hp : ∃ k' ≤ xs.length, (xs.map Prod.fst).take k = (xs.map Prod.fst).take k' ∧
        (e = 0 → 0 < k' ∨ xs = []) := ⟨k, by simpa using hk, rfl, fun h => absurd h he⟩
    iapply wp_value'
    iapply HΦ $$ %_ %_ %hp Hfd Hm Hbs

/-- A racing `pread(fd, n, off)` (no `OsMeta`, as minibolt's `Snapshot`): where it reaches a
byte the client holds (any fraction), it reads it; on success it reaches every such byte below
`off + n`. Elsewhere the bytes, and how far past them it reads, are arbitrary. -/
theorem wp_osPRead_racy (fd off n : w64) (dq dqb : DFrac) (d : OsFd) (lo : Nat)
    (xs : List (ByteG)) (hE : ↑osN ⊆ E) (hrd : d.readable = true) (hoff : 0 ≤ off.toInt)
    (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osBytes (L := L) d.ino lo dqb xs -∗
      (∀ r : List w8, ∀ e : w64,
        ⌜∀ k (hk : k < xs.length), off.toNat ≤ lo + k → lo + k < off.toNat + n.toNat →
          ∀ (h : lo + k - off.toNat < r.length), r[lo + k - off.toNat] = xs[k].1⌝ -∗
        osFd (L := L) fd dq d -∗ osBytes (L := L) d.ino lo dqb xs -∗ Φ (PairV (#r) (#e))) -∗
      WP (ExternalOp fsExt.name "PRead" (Val (PairV (#fd) (PairV (#off) (#n))))) @ s; E
        {{ Φ }} := by
  iintro #Hinv Hfd Hbs HΦ
  iapply wp_os_step "PRead" _ Φ (by simp [val.isPanic]) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  icases osBytes_lookup hcoh d.ino lo dqb xs $$ HAb Htok Hbs with %Hbl
  unfold osFd
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  have hfd : st.proc.fds !! fd = some d := hcoh.fds ▸ Hfdl
  obtain ⟨f, hf⟩ := hwf.fds fd d hfd
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, h, st, ⟨fd, off, n, d, _, rfl, hfd, hrd, hoff, readSees_exists hf _ _, rfl,
      Or.inl (full_read _)⟩, mapsFresh_same rfl, heapRendered_same hwf rfl rfl Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hfr, Hr⟩ := Hst
  simp only [IsFsStep] at Hst
  obtain ⟨fd', off', n', d', r, hv, hfd', -, -, hrs, rfl, hres⟩ := Hst
  injection hv with h1 h2
  injection h2 with h3 h4
  cases go.intoVal_inj h1; cases go.intoVal_inj h3; cases go.intoVal_inj h4
  simp only [FdOpen, hfd, Option.some.injEq] at hfd'; subst hfd'
  obtain ⟨⟨sz, hss, hrl⟩, hrb⟩ := hrs
  have key : ∀ k (hk : k < xs.length), off.toNat ≤ lo + k → lo + k < off.toNat + n.toNat →
      lo + k - off.toNat < r.length ∧
      ∀ (h : lo + k - off.toNat < r.length), r[lo + k - off.toNat] = xs[k].1 := by
    intro k hk h1 h2
    obtain ⟨f', hf', hb, hn⟩ := Hbl k hk
    rw [hf] at hf'; cases hf'
    have hlt : lo + k < f.size := by rw [← contents_length]; exact (List.getElem?_eq_some_iff.1 hb).1
    have hgt := statSees_gt hcoh hf hlt hn hss
    refine ⟨by rw [hrl]; omega, fun hlt' => ?_⟩
    have hn' : ¬ InflightAt st' d.ino (off.toNat + (lo + k - off.toNat)) := by
      rw [show off.toNat + (lo + k - off.toNat) = lo + k by omega]; exact hn
    have := hrb _ hlt' hn'
    simp only [hf, Option.map_some, Option.bind_some] at this
    rw [show off.toNat + (lo + k - off.toNat) = lo + k by omega, hb] at this
    exact (Option.some.inj this).symm
  imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
  · iframe
  imodintro
  iexists Γb, Γm, Γf, Γt
  iframe
  isplitr
  · ipureintro; exact ⟨hwf, hcoh⟩
  have hres' : ∃ k' e, e' = osRes (#(r.take k')) e := by
    rcases hres with ⟨k', -, -, rfl⟩ | ⟨k', e, -, -, rfl⟩
    · exact ⟨k', 0, rfl⟩
    · exact ⟨k', e, rfl⟩
  obtain ⟨k', e, rfl⟩ := hres'
  iapply wp_value'
  iapply HΦ $$ %_ %_ %(fun k hk h1 h2 hlt => by
    have h' : lo + k - off.toNat < r.length := by simp at hlt; omega
    simp only [List.getElem_take]; exact (key k hk h1 h2).2 h') Hfd Hbs

/-- The facts `osBytes_lookup` gives, for every range of a list of held ranges. -/
theorem osBytes_lookup_list {st : OsState} {Γb Γm Γf Γt} (hcoh : OsCoh st Γb Γm Γf Γt)
    (p : Ino) :
    ∀ (rs : List (Nat × DFrac × List (ByteG))),
    ⊢ gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γb Γb -∗ tokRes (gooseOsGS (L := L)) Γt -∗
      ([∗list] x ∈ rs, osBytes (L := L) p x.1 x.2.1 x.2.2) -∗
      ⌜∀ x ∈ rs, ∀ k (hk : k < x.2.2.length), ∃ f, st.file p = some f ∧
        f.contents[x.1 + k]? = some x.2.2[k].1 ∧ ¬ InflightAt st p (x.1 + k)⌝
  | [] => by
    iintro _ _ _; ipureintro; intro x hx; cases hx
  | x :: rs => by
    iintro HAb Htok Hbs
    icases BigSepL.bigSepL_cons.1 $$ Hbs with ⟨H1, H2⟩
    icases osBytes_lookup hcoh p x.1 x.2.1 x.2.2 $$ HAb Htok H1 with %h1
    icases osBytes_lookup_list hcoh p rs $$ HAb Htok H2 with %h2
    ipureintro
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1
    · exact h2 y hy

/-- `wp_osPRead_racy` for a list of held ranges (each `(lo, dq, xs)`: `osBytes p lo dq xs`), and: a
successful `pread` that read nothing reached no held byte of its range (the file's size, which a
`pread` reads up to, is past every held byte). -/
theorem wp_osPRead_racy_list (fd off n : w64) (dq : DFrac) (d : OsFd)
    (rs : List (Nat × DFrac × List ByteG)) (hE : ↑osN ⊆ E) (hrd : d.readable = true)
    (hoff : 0 ≤ off.toInt) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗
      ([∗list] x ∈ rs, osBytes (L := L) d.ino x.1 x.2.1 x.2.2) -∗
      (∀ r : List w8, ∀ e : w64,
        ⌜∀ x ∈ rs, ∀ k (hk : k < x.2.2.length), off.toNat ≤ x.1 + k →
          x.1 + k < off.toNat + n.toNat →
          ∀ (h : x.1 + k - off.toNat < r.length), r[x.1 + k - off.toNat] = x.2.2[k].1⌝ -∗
        ⌜e = W64 0 → r = [] → ∀ x ∈ rs, ∀ k (_ : k < x.2.2.length), off.toNat ≤ x.1 + k →
          x.1 + k < off.toNat + n.toNat → False⌝ -∗
        osFd (L := L) fd dq d -∗ ([∗list] x ∈ rs, osBytes (L := L) d.ino x.1 x.2.1 x.2.2) -∗
        Φ (PairV (#r) (#e))) -∗
      WP (ExternalOp fsExt.name "PRead" (Val (PairV (#fd) (PairV (#off) (#n))))) @ s; E
        {{ Φ }} := by
  iintro #Hinv Hfd Hbs HΦ
  iapply wp_os_step "PRead" _ Φ (by simp [val.isPanic]) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  icases osBytes_lookup_list hcoh d.ino rs $$ HAb Htok Hbs with %Hbl
  unfold osFd
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  have hfd : st.proc.fds !! fd = some d := hcoh.fds ▸ Hfdl
  obtain ⟨f, hf⟩ := hwf.fds fd d hfd
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, h, st, ⟨fd, off, n, d, _, rfl, hfd, hrd, hoff, readSees_exists hf _ _, rfl,
      Or.inl (full_read _)⟩, mapsFresh_same rfl, heapRendered_same hwf rfl rfl Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hfr, Hr⟩ := Hst
  simp only [IsFsStep] at Hst
  obtain ⟨fd', off', n', d', r, hv, hfd', -, -, hrs, rfl, hres⟩ := Hst
  injection hv with h1 h2
  injection h2 with h3 h4
  cases go.intoVal_inj h1; cases go.intoVal_inj h3; cases go.intoVal_inj h4
  simp only [FdOpen, hfd, Option.some.injEq] at hfd'; subst hfd'
  obtain ⟨⟨sz, hss, hrl⟩, hrb⟩ := hrs
  have key : ∀ x ∈ rs, ∀ k (hk : k < x.2.2.length), off.toNat ≤ x.1 + k →
      x.1 + k < off.toNat + n.toNat →
      x.1 + k - off.toNat < r.length ∧
      ∀ (h : x.1 + k - off.toNat < r.length), r[x.1 + k - off.toNat] = x.2.2[k].1 := by
    intro x hx k hk h1 h2
    obtain ⟨f', hf', hb, hn⟩ := Hbl x hx k hk
    rw [hf] at hf'; cases hf'
    have hlt : x.1 + k < f.size := by rw [← contents_length]; exact (List.getElem?_eq_some_iff.1 hb).1
    have hgt := statSees_gt hcoh hf hlt hn hss
    refine ⟨by rw [hrl]; omega, fun hlt' => ?_⟩
    have hn' : ¬ InflightAt st' d.ino (off.toNat + (x.1 + k - off.toNat)) := by
      rw [show off.toNat + (x.1 + k - off.toNat) = x.1 + k by omega]; exact hn
    have := hrb _ hlt' hn'
    simp only [hf, Option.map_some, Option.bind_some] at this
    rw [show off.toNat + (x.1 + k - off.toNat) = x.1 + k by omega, hb] at this
    exact (Option.some.inj this).symm
  imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
  · iframe
  imodintro
  iexists Γb, Γm, Γf, Γt
  iframe
  isplitr
  · ipureintro; exact ⟨hwf, hcoh⟩
  have hres' : ∃ k' e, e' = osRes (#(r.take k')) e ∧ (e = W64 0 → r.take k' = [] → r = []) := by
    rcases hres with ⟨k', -, hk0, rfl⟩ | ⟨k', e, -, he, rfl⟩
    · refine ⟨k', 0, rfl, fun _ ht => ?_⟩
      rcases List.take_eq_nil_iff.1 ht with h0 | h0
      · rcases hk0 with h | h
        · omega
        · exact h
      · exact h0
    · exact ⟨k', e, rfl, fun h => absurd (by rw [h]; rfl) he⟩
  obtain ⟨k', e, rfl, hemp⟩ := hres'
  iapply wp_value'
  iapply HΦ $$ %_ %_ %(fun x hx k hk h1 h2 hlt => by
    have h' : x.1 + k - off.toNat < r.length := by simp at hlt; omega
    simp only [List.getElem_take]; exact (key x hx k hk h1 h2).2 h')
    %(fun he ht x hx k hk h1 h2 => by
      have h := (key x hx k hk h1 h2).1; rw [hemp he ht] at h; simp at h) Hfd Hbs

/-- Where a sync makes zeros known from: the size if the page cache is known zero from it to the end
of its page (`cz`), else the end of that page (`OsFile.synced`: past it the disk holds zeros). -/
def OsMeta.syncZ (m : OsMeta) : Nat := if pageEnd m.size ≤ m.cz then m.size else pageEnd m.size

/-- The `OsMeta` after a successful sync: the size is durable, every byte is durable, zeros from
`syncZ` on (`OsFile.synced`: the end of the size's last page, or the size itself if the page cache is
known zero to that end); no resize stamps known (every byte durable, no candidate stamped by one). -/
def OsMeta.synced (m : OsMeta) : OsMeta :=
  { m with
    lo := m.size, hi := m.size, dlo := 0, dhi := 0, zf := some m.syncZ, tc := ∅, rz := [],
    xs := some [m.size] }

theorem OsMeta.size_le_syncZ (m : OsMeta) : m.size ≤ m.syncZ := by
  unfold OsMeta.syncZ; have := le_pageEnd m.size; split <;> omega

theorem OsMeta.syncZ_le (m : OsMeta) : m.syncZ ≤ pageEnd m.size := by
  unfold OsMeta.syncZ; have := le_pageEnd m.size; split <;> omega

/-- A sync of a file whose page cache is known zero from its size to the end of its page makes the
zeros known from the size on. -/
theorem OsMeta.synced_zf_size (m : OsMeta) (h : pageEnd m.size ≤ m.cz) : m.synced.zf = some m.size := by
  simp [OsMeta.synced, OsMeta.syncZ, h]

/-- The `n` bytes from `lo` hold every byte below the size that `m` says may not be durable (those
in `[dlo, dhi)`). -/
def OsMeta.Covers (m : OsMeta) (lo n : Nat) : Prop :=
  ∀ b, b < m.size → m.dlo ≤ b → b < m.dhi → lo ≤ b ∧ b < lo + n

/-- All the bytes below the size hold every one that may not be durable. -/
theorem OsMeta.covers_whole (m : OsMeta) {n : Nat} (hn : n = m.size) : m.Covers 0 n :=
  fun _ hb _ _ => ⟨Nat.zero_le _, by omega⟩

/-- `fsync(fd)` (and `fdatasync`), with the whole of the file's `OsMeta` (so that no change is in
flight on it), two runs of its bytes, whole, and runs `rs` of bytes known durable (each `durB`, at
any fraction), which hold every byte below the size that may not be durable. On success the file
is durable: its size, its bytes (those given whole come back `durB`, the durable ones are
unchanged), zeros past its last page; on failure, which is never `EINTR`, nothing changes. -/
theorem wp_osFsync2 (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (lo : Nat) (xs : List ByteG)
    (lo2 : Nat) (ys : List ByteG)
    (rs : List (Nat × DFrac × List ByteG)) (hdur : ∀ r ∈ rs, ∀ y ∈ r.2.2, y = durB y.1)
    (hcov : ∀ b, b < m.size → m.dlo ≤ b → b < m.dhi →
      (lo ≤ b ∧ b < lo + xs.length) ∨ (lo2 ≤ b ∧ b < lo2 + ys.length) ∨
        ∃ r ∈ rs, r.1 ≤ b ∧ b < r.1 + r.2.2.length)
    (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) m -∗
      osBytes (L := L) d.ino lo (DFrac.own 1) xs -∗ osBytes (L := L) d.ino lo2 (DFrac.own 1) ys -∗
      ([∗list] r ∈ rs, osBytes (L := L) d.ino r.1 r.2.1 r.2.2) -∗
      (∀ e : w64,
        ((⌜e = 0⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m.synced ∗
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
  -- the synced state, as `FilesSame` of itself (the shape the lemmas below take)
  have hcc := filesSame_refl (st.setFile d.ino (f.synced (InflightAt st d.ino ·)))
  have hwfS : OsWf (st.setFile d.ino (f.synced (InflightAt st d.ino ·))) :=
    osWf_filesSame hcc hwfS0
  have hcvS : cellView (st.setFile d.ino (f.synced (InflightAt st d.ino ·))) =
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
    imod gAuth_update _ _ _ _ _ m.synced $$ HAm Hm with ⟨HAm, Hm⟩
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
      refine osCoh_setFile hcoh hf Hnt _ m.synced _ rfl rfl ?_ ?_ ?_ ?_ (Nat.le_refl _)
        (fun c hc => hcoh.cut_le d.ino m c Hml hc)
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
          · obtain ⟨f1, hf1, hb, hx1, hmem, hrel⟩ := hcoh.bytes _ _ _ hx
            rw [hf] at hf1; cases hf1
            simp only [cutOf, Hml, Option.bind_some] at hrel
            refine ⟨hb, by rw [synced_cache_lt f _ b hb]; exact hx1, hmem, ?_⟩
            rw [synced_cand f _ b (hnoI b), synced_cache_lt f _ b hb, ← hx1]
            show CandRel m.cut x.2 [(x.1, 0)]
            rename_i hn2 hn
            by_cases hdd : m.dlo ≤ b ∧ b < m.dhi
            · rcases hcov b (by rw [hmo.size]; exact hb) hdd.1 hdd.2 with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ |
                ⟨r, hr, hr1, hr2⟩
              · exact absurd ⟨rfl, by omega, by simp; omega⟩ hn
              · exact absurd ⟨rfl, by omega, by simp; omega⟩ hn2
              · have hy := Hrl r hr (b - r.1) (by omega)
                rw [show r.1 + (b - r.1) = b by omega, hx] at hy
                have hd := hdur r hr _ (List.getElem_mem (show b - r.1 < r.2.2.length by omega))
                rw [← Option.some.inj hy] at hd
                have h2 : x.2 = [(x.1, 0)] := congrArg Prod.snd hd
                rw [h2]; exact CandRel.dur _ _
            · have hd := hmo.dur b hb hdd
              rw [hx1, ← hd]; exact hrel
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

/-- `wp_osFsync2` with one run of the file's bytes, whole. -/
theorem wp_osFsyncD (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (lo : Nat) (xs : List ByteG)
    (rs : List (Nat × DFrac × List ByteG)) (hdur : ∀ r ∈ rs, ∀ y ∈ r.2.2, y = durB y.1)
    (hcov : ∀ b, b < m.size → m.dlo ≤ b → b < m.dhi →
      (lo ≤ b ∧ b < lo + xs.length) ∨ ∃ r ∈ rs, r.1 ≤ b ∧ b < r.1 + r.2.2.length)
    (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) m -∗
      osBytes (L := L) d.ino lo (DFrac.own 1) xs -∗
      ([∗list] r ∈ rs, osBytes (L := L) d.ino r.1 r.2.1 r.2.2) -∗
      (∀ e : w64,
        ((⌜e = 0⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m.synced ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) (xs.map (fun x => durB x.1))) ∨
         (⌜e ≠ 0 ∧ e ≠ EINTR⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) xs)) -∗
        osFd (L := L) fd dq d -∗ ([∗list] r ∈ rs, osBytes (L := L) d.ino r.1 r.2.1 r.2.2) -∗
        Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd Hm Hbs Hrs HΦ
  iapply wp_osFsync2 fd dq d m lo xs 0 [] rs hdur
    (fun b h1 h2 h3 => (hcov b h1 h2 h3).elim .inl (fun h => .inr (.inr h))) hE Φ
    $$ Hinv Hfd Hm Hbs [] Hrs
  · unfold osBytes; iapply (bytesG_nil _ _ _ _).2; iempintro
  iintro %e Hr Hfd Hrs
  iapply HΦ $$ [Hr] Hfd Hrs
  icases Hr with (⟨%he, Hm, Hb, -⟩ | ⟨%he, Hm, Hb, -⟩)
  · ileft; iframe; ipureintro; exact he
  · iright; iframe; ipureintro; exact he

/-- `fsync(fd)` (and `fdatasync`), with the whole of the file's `OsMeta` (so that no change is in
flight on it) and its bytes from `lo`, whole, which hold every byte that may not be durable
(`OsMeta.Covers`). On success the file is durable: its size, its bytes (those given come back
`durB`), zeros past its last page; on failure, which is never `EINTR`, nothing changes. -/
theorem wp_osFsync (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (lo : Nat) (xs : List ByteG)
    (hcov : m.Covers lo xs.length) (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) m -∗
      osBytes (L := L) d.ino lo (DFrac.own 1) xs -∗
      (∀ e : w64,
        ((⌜e = 0⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m.synced ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) (xs.map (fun x => durB x.1))) ∨
         (⌜e ≠ 0 ∧ e ≠ EINTR⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m ∗
            osBytes (L := L) d.ino lo (DFrac.own 1) xs)) -∗
        osFd (L := L) fd dq d -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd Hm Hbs HΦ
  iapply wp_osFsyncD fd dq d m lo xs [] (fun _ h => nomatch h)
    (fun b h1 h2 h3 => .inl (hcov b h1 h2 h3)) hE Φ $$ Hinv Hfd Hm Hbs []
  · iapply BigSepL.bigSepL_nil.2; iempintro
  iintro %e Hr Hfd -
  iapply HΦ $$ Hr Hfd

/-- The `OsMeta` after a successful sync without the bytes, at change number `c`: the byte
resources' candidates now relate to the state's through the cut `c` (`CandRel`), the candidates
known past the size are forgotten, and zeros are known from the end of the size's last page on. -/
def OsMeta.bsynced (m : OsMeta) (c : Nat) : OsMeta :=
  { m with cut := some c, zf := some (pageEnd m.size), tc := ∅, xs := some [m.size] }

/-- The resource's candidates' stamps are at most `S` if the state's are and the cut is. -/
theorem CandRel.stamps_le {o : Option Nat} {cs sc : Cands} (h : CandRel o cs sc) {S : Nat}
    (hs : ∀ p ∈ sc, p.2 ≤ S) (ho : ∀ c, o = some c → c ≤ S) : ∀ p ∈ cs, p.2 ≤ S := by
  intro p hp
  cases o with
  | none => simp only [CandRel] at h; subst h; exact hs p hp
  | some c =>
    obtain ⟨h1, -⟩ := h
    by_cases hc : c < p.2
    · have : p ∈ sc.filter (fun p => decide (c < p.2)) := by
        rw [h1]; exact List.mem_filter.2 ⟨hp, by simp [hc]⟩
      exact hs p (List.mem_filter.1 this).1
    · exact Nat.le_trans (Nat.le_of_not_lt hc) (ho c rfl)

/-- **`fsync(fd)` (and `fdatasync`) without the bytes**, with the whole of the file's `OsMeta` (so
that no change is in flight on it). On success the size is durable and the `OsMeta` is `m.bsynced
c` for some change number `c`: the size and the mappings are as before, and the byte resources,
wherever they are, stay as they are (their candidates relate to the state's through the cut). On
failure, which is never `EINTR`, nothing changes. For a client whose in-process proof never looks
at crash candidates (bbolt), and whose not-yet-durable bytes it does not hold together. -/
theorem wp_osFsyncB (fd : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (hE : ↑osN ⊆ E)
    (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) m -∗
      (∀ e : w64,
        ((⌜e = 0⌝ ∗ ∃ c, osMeta (L := L) d.ino (DFrac.own 1) (m.bsynced c)) ∨
         (⌜e ≠ 0 ∧ e ≠ EINTR⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m)) -∗
        osFd (L := L) fd dq d -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Fsync" (Val (#fd))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd Hm HΦ
  iapply wp_os_step "Fsync" _ Φ (by simp) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  unfold osFd osMeta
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
  -- the synced state, as `FilesSame` of itself (the shape the lemmas below take)
  have hcc := filesSame_refl (st.setFile d.ino (f.synced (InflightAt st d.ino ·)))
  have hwfS : OsWf (st.setFile d.ino (f.synced (InflightAt st d.ino ·))) :=
    osWf_filesSame hcc hwfS0
  have hcvS : cellView (st.setFile d.ino (f.synced (InflightAt st d.ino ·))) =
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
    imod gAuth_update _ _ _ _ _ (m.bsynced st.fs.stamp) $$ HAm Hm with ⟨HAm, Hm⟩
    imod cells_same hwf hwfS Hr Hfr rfl hcvS $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
    · iframe
    imodintro
    iexists Γb, _, Γf, Γt
    iframe
    isplitr
    · ipureintro
      refine ⟨hwfS, osCoh_filesSame hcc ?_⟩
      refine osCoh_setFile hcoh hf Hnt Γb (m.bsynced st.fs.stamp) _ rfl rfl ?_ ?_ ?_
        (fun _ _ _ => rfl) (Nat.le_refl _) (fun c hc => ?_)
      · refine ⟨by simp [OsMeta.bsynced, hmo.size, f', synced_size],
          fun s hs => by
            simp only [OsMeta.bsynced, f', OsFile.synced] at hs ⊢; subst hs
            have := hmo.lo _ hszf.1; have := hmo.size; omega,
          fun s hs => by
            simp only [OsMeta.bsynced, f', OsFile.synced] at hs ⊢; subst hs
            have := hmo.hi _ hszf.1; have := hmo.size; omega, hmo.maps,
          fun t c ht hc => absurd hc (hni t c ht), ?_, ?_, ?_, ?_, ?_,
          fun b hb => by
            simp only [f', synced_size] at hb
            simp only [f', OsFile.synced, if_neg (hnoI b)]
            exact diskByte_past hb, OsFile.xs_synced hmo.size⟩
        rotate_right
        · intro z hz b hb
          simp only [OsMeta.bsynced, Option.some.injEq] at hz; subst hz
          simp only [f', OsFile.synced, if_neg (hnoI b)]
          rw [diskByte_past (by rw [← hmo.size]; exact hb)]
        · intro b _ _; exact synced_cand f _ b (hnoI b)
        · intro z hz
          simp only [OsMeta.bsynced, Option.some.injEq] at hz; subst hz
          refine ⟨by rw [hmo.size]; exact le_pageEnd _, fun b hb => ?_⟩
          rw [synced_cand f _ b (hnoI b)]
          simp only [f', OsFile.synced, if_neg (hnoI b)]
          rw [diskByte_past (by rw [← hmo.size]; exact hb)]
        · intro b c _ hc; simp [OsMeta.bsynced] at hc
        · intro b hb hbz
          have hsz := hmo.size
          simp only [f', OsFile.synced, if_neg (hnoI b)]
          simp only [OsMeta.bsynced] at hbz
          unfold diskByte; split
          · exact hmo.cz b (by simp only [f', synced_size] at hb; omega) hbz
          · rfl
      · intro b x hx
        obtain ⟨f1, hf1, hb, hx1, hmem, hrel⟩ := hcoh.bytes _ _ _ hx
        rw [hf] at hf1; cases hf1
        simp only [cutOf, Hml, Option.bind_some] at hrel
        refine ⟨hb, by rw [synced_cache_lt f _ b hb]; exact hx1, hmem, ?_⟩
        rw [synced_cand f _ b (hnoI b), synced_cache_lt f _ b hb, ← hx1]
        have hst := hrel.stamps_le (fun p hp => hwf.stamps _ f b p hf hp)
          (fun c hc => hcoh.cut_le d.ino m c Hml hc)
        obtain ⟨s0, hs0⟩ := hmem
        refine ⟨?_, fun p hp => ?_⟩
        · have h1 : x.2.filter (fun p => decide (st.fs.stamp < p.2)) = [] :=
            List.filter_eq_nil_iff.2 (fun p hp => by have := hst p hp; simp; omega)
          rw [h1]; simp
        · simp at hp; subst hp; exact ⟨s0, hs0⟩
      · intro b hb; exact hcoh.bytes_full _ f b hf hb
      · simp only [OsMeta.bsynced, Option.some.injEq] at hc; subst hc; exact Nat.le_refl _
    iapply wp_value'
    iapply HΦ $$ [Hm] Hfd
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
    iapply HΦ $$ [Hm] Hfd
    iright; iframe; ipureintro; exact ⟨he, hEINTR⟩

/-- What an `mmap` of `len` bytes of the file of `d`, whose `OsMeta` is `m`, gives back to
`wp_osMmapG`'s accessor: the `OsMeta` as it was when the call did not return (`none`, the step to
itself, `MmapStall`); on success (`some (base, 0)`), fresh cells at `base`, whose client halves hold
the file's bytes, then holes past its end, inside the address space, and the mapping in the
`OsMeta`; on failure (`some (null, e)`), `e ≠ 0` with `Fail e`. -/
def mmapRes (Fail : w64 → Prop) (d : OsFd) (len : w64) (m : OsMeta) :
    Option (Loc × w64) → IProp GF
  | none => osMeta (L := L) d.ino (DFrac.own 1) m
  | some (base, e) => iprop(
      (⌜e = 0 ∧ 0 < base.addr ∧ base.addr + len.toNat ≤ maxAddr⌝ ∗
          osMeta (L := L) d.ino (DFrac.own 1) ({ m with maps := <[base := len.toNat]> m.maps }) ∗
          ∃ bs : List w8, ⌜bs.length = m.size⌝ ∗
            cellsR base 0 len.toNat (fun i => toCellVal bs[i]?)) ∨
       (⌜e ≠ 0 ∧ base = null ∧ Fail e⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) m))

/-- What `wp_osMmapG`'s accessor gives back: its resource `R` when the call did not return, `Ψ` of
the result when it did. -/
def mmapPost (R : IProp GF) (Ψ : Loc → w64 → IProp GF) : Option (Loc × w64) → IProp GF
  | none => R
  | some (base, e) => Ψ base e

/-- **`mmap`, through an accessor of the file's whole `OsMeta`**: `mmap(nil, len, PROT_READ,
MAP_SHARED[|MAP_POPULATE], fd, 0)`, with the whole `OsMeta` of the file (so that no change is in
flight on it) from the accessor `R ={E \ ↑osN, E'}=∗ …`, opened at each step of the call, closed
again with `R` back when the call does not return (`MmapStall`: no room for the mapping, the step
to itself; Löb induction), with the result otherwise (`mmapRes`). The accessor may open an
invariant that holds the `OsMeta`, which an atomic step could not: the call need not return.
A failure's errno has `Fail` (`hfail`: what the semantics' step says of it, from a state where
`fd` is open as `d`; `True` with no premise, `False` under `NoMapLockErr`). -/
theorem wp_osMmapG (fd off len prot fl : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (E' : CoPset)
    (hE : ↑osN ⊆ E) (hrd : d.readable = true) (hoff : off = 0) (hlen : 0 < len.toInt)
    (hprot : prot.toNat = PROT_READ)
    (hfl : fl.toNat = MAP_SHARED ∨ fl.toNat = MAP_SHARED + MAP_POPULATE) (Fail : w64 → Prop)
    (hfail : ∀ h st e h' st', st.proc.fds !! fd = some d →
      ExtSemantics.step (E := fsExt) GoLocalContext.typeFns "Mmap"
        (PairV (#fd) (PairV (#off) (PairV (#len) (PairV (#prot) (#fl))))) h st ()
        (osRes (#null) e) h' st' () → e ≠ 0 → Fail e)
    (R : IProp GF) (Ψ : Loc → w64 → IProp GF) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗
      □ (R ={E \ ↑osN, E'}=∗ osMeta (L := L) d.ino (DFrac.own 1) m ∗
          ∀ r, mmapRes (L := L) Fail d len m r ={E', E \ ↑osN}=∗ mmapPost R Ψ r) -∗
      (∀ base e, Ψ base e -∗ osFd (L := L) fd dq d -∗ Φ (PairV (#base) (#e))) -∗
      osFd (L := L) fd dq d -∗ R -∗
      WP (ExternalOp fsExt.name "Mmap"
        (Val (PairV (#fd) (PairV (#off) (PairV (#len) (PairV (#prot) (#fl))))))) @ s; E {{ Φ }} := by
  iintro #Hinv #Hacc
  iloeb as IH
  iintro HΦ Hfd HR
  iapply wp_os_stepXF "Mmap" _ Φ (by simp [val.isPanic]) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  imod Hacc $$ HR with ⟨Hm, Hcl⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ E' from Std.LawfulSet.empty_subset)
  iintro Hclose2
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  unfold osFd osMeta
  icases gFdElem_lookup _ _ _ _ _ _ $$ HAf Hfd with %Hfdl
  icases gAuth_lookup _ _ _ _ _ _ $$ HAm Hm with %Hml
  icases tokRes_meta_whole _ $$ Htok Hm with %Hnt
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  have hfd : st.proc.fds !! fd = some d := hcoh.fds ▸ Hfdl
  obtain ⟨f, hf, hmo⟩ := coh_meta hcoh Hml
  have hnt := noInfl_of_noTok hcoh Hnt
  have hnoI : ∀ i, ¬ InflightAt st d.ino i := by
    rintro i ⟨t, c, ht, hcp, -⟩; exact hnt t c ht hcp
  isplitr
  · ipureintro
    exact ⟨_, h, st, .inl ⟨⟨fd, off, len, prot, fl, d, rfl, hfd, hrd, hoff, hlen, hprot, hfl,
      .inr ⟨1, by decide, rfl, rfl⟩⟩, mapsFresh_same rfl, heapRendered_same hwf rfl rfl Hag⟩⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hsem⟩ := Hst
  imod Hclose2
  rcases Hst with ⟨Hst, Hfr, Hr⟩ | ⟨-, -, -, rfl, rfl, rfl⟩ | ⟨hG, -⟩
  rotate_left
  · -- no room for the mapping: the step to itself, then the call again
    imod Hcl $$ %none [Hm] with HR
    · unfold mmapRes osMeta; iexact Hm
    imodintro
    iexists Γb, Γm, Γf, Γt
    isplitl [HAb HAm HAf HAt Htok Hcells Hσ]
    · iframe
      ipureintro; exact ⟨hwf, hcoh⟩
    unfold mmapPost
    iapply IH $$ HΦ Hfd HR
  · exact absurd hG (by decide)
  simp only [IsFsStep] at Hst
  obtain ⟨fd', off', len', prot', fl', d', hv, hfd', -, -, hlen', -, -, hres⟩ := Hst
  injection hv with h1 h2; injection h2 with h3 h4; injection h4 with h5 h6
  injection h6 with h7 h8
  cases go.intoVal_inj h1; cases go.intoVal_inj h5
  simp only [FdOpen, hfd, Option.some.injEq] at hfd'; subst hfd'
  have hn0 : 0 < len.toNat := by
    have := BitVec.toInt_eq_toNat_cond len
    split at this <;> omega
  rcases hres with ⟨base, hpos, -, hnone, hst', rfl⟩ | ⟨e, he, rfl, rfl⟩
  · -- success
    generalize hn : len.toNat = n at hst' hn0 ⊢
    have hfresh := Hfr base ⟨d.ino, n⟩ (by rw [hst']; exact GMap.lookup_insert _ _ _) hnone
    obtain ⟨hmax, hfree⟩ := hfresh
    -- the new cells were not mapped
    have hnotmapped : ∀ k, k < n → ¬ Mapped st (base +ₗ (k : Int)) := by
      intro k hk hm
      obtain ⟨x, hx⟩ := cellView_isSome hwf hm
      obtain ⟨m0, hm0⟩ := Hag _ x hx
      rw [hfree k (by simpa using hk)] at hm0; cases hm0
    have hwf' : OsWf st' := by
      rw [hst']
      refine { hwf with maps := ?_, maps_disj := ?_ }
      · intro b m0 hb
        simp only [OsState.setProc, GMap.lookup_insert_eq_iff] at hb
        split at hb
        · rename_i heq; subst heq; cases hb; exact ⟨⟨f, hf⟩, hpos, by simpa using hmax, hn0⟩
        · exact hwf.maps b m0 hb
      · intro b1 m1 b2 m2 hb1 hb2 hne
        simp only [OsState.setProc, GMap.lookup_insert_eq_iff] at hb1 hb2
        have key : ∀ b m0, st.proc.maps !! b = some m0 →
            base.addr + n ≤ b.addr ∨ b.addr + m0.len ≤ base.addr := by
          intro b m0 hb
          obtain ⟨-, -, -, hl0⟩ := hwf.maps b m0 hb
          apply Classical.byContradiction; intro hc
          simp only [not_or, Int.not_le] at hc
          by_cases hle : b.addr ≤ base.addr
          · apply hnotmapped 0 hn0
            exact ⟨m0.ino, (base.addr - b.addr).toNat, b, m0, hb, rfl, by omega,
              by cases b; cases base; simp [Loc.add] at *; omega⟩
          · apply hnotmapped (b.addr - base.addr).toNat (by omega)
            exact ⟨m0.ino, 0, b, m0, hb, rfl, hl0, by cases b; cases base; simp [Loc.add] at *; omega⟩
        split at hb1 <;> split at hb2
        · subst_vars; exact absurd rfl hne
        · subst_vars; cases hb1; exact key b2 m2 hb2
        · subst_vars; cases hb2; exact (key b1 m1 hb1).symm
        · exact hwf.maps_disj b1 m1 b2 m2 hb1 hb2 hne
    have hI : ∀ q i, InflightAt st' q i = InflightAt st q i := fun q i => by rw [hst']; rfl
    have hT : ((List.range n).map (fun (k : Nat) => base +ₗ (k : Int))).Nodup :=
      by
        unfold List.Nodup; rw [List.pairwise_map]
        exact List.nodup_range.imp (fun {a b} hab he => hab (by have := loc_add_inj _ he; omega))
    have hmemT : ∀ l, l ∈ (List.range n).map (fun (k : Nat) => base +ₗ (k : Int)) ↔
        ∃ k, k < n ∧ l = base +ₗ (k : Int) := by
      intro l; simp only [List.mem_map, List.mem_range]; constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    have hmapsT : ∀ k, k < n → MapsTo st' (base +ₗ (k : Int)) d.ino k :=
      fun k hk => ⟨base, ⟨d.ino, n⟩, by rw [hst']; exact GMap.lookup_insert _ _ _, rfl, hk, rfl⟩
    let vf : Nat → val := fun i => toCellVal f.contents[i]?
    have hcb : ∀ i, cellByte st' d.ino i = f.contents[i]? := fun i => by
      subst hst'; exact cellByte_noinfl (st := (st.setProc { st.proc with maps := _, mapDesc := _ })) hf (hnoI i)
    imod cells_step st st' h h' _ ∅ (mkCellsR base vf 0 n) hwf hwf' Hr Hfr
      (fun b m0 hb => by
        simp only [hst', OsState.setProc, GMap.lookup_insert_eq_iff] at hb
        split at hb
        · subst_vars; exact .inl hnone
        · exact .inr hb)
      hT
      (fun l hl => by
        obtain ⟨k, hk, rfl⟩ := (hmemT l).1 hl; exact .inr ⟨_, _, hmapsT k hk⟩)
      (fun l v h => by simp at h)
      (fun l v hl => by
        rw [lookup_mkCellsR] at hl
        split at hl
        · rename_i hc
          cases hl
          have hl' : l = base +ₗ ((l.addr - base.addr).toNat : Int) := by
            cases l; cases base; simp [Loc.add] at hc ⊢; omega
          refine ⟨(hmemT l).2 ⟨_, by omega, hl'⟩, _, ?_, rfl⟩
          rw [hl', cellView_mapsTo hwf' (hmapsT _ (by omega)), hI, hcb]
          simp only [hnoI, decide_false, Option.some.injEq, Prod.mk.injEq, and_true]
          congr 2; simp only [Loc.add]; omega
        · cases hl)
      (fun l hl _ x hx => absurd (mapped_of_cellView hx) (by
        obtain ⟨k, hk, rfl⟩ := (hmemT l).1 hl; exact hnotmapped k hk))
      (fun l hl hc => by
        obtain ⟨k, hk, rfl⟩ := (hmemT l).1 hl
        rw [lookup_mkCellsR, dif_pos (by simp [Loc.add]; omega)] at hc; cases hc)
      (fun l hl => by
        apply cellView_lookup_congr hwf hwf' (by rw [hst']; rfl) (by rw [hst']; rfl)
        intro q i
        constructor
        · rintro ⟨b, m0, hb, hp, hi, rfl⟩
          simp only [hst', OsState.setProc, GMap.lookup_insert_eq_iff] at hb
          split at hb
          · subst_vars; cases hb; exact absurd ((hmemT _).2 ⟨i, hi, rfl⟩) hl
          · exact ⟨b, m0, hb, hp, hi, rfl⟩
        · rintro ⟨b, m0, hb, hp, hi, rfl⟩
          refine ⟨b, m0, ?_, hp, hi, rfl⟩
          simp only [hst', OsState.setProc, GMap.lookup_insert_eq_iff]
          split
          · subst_vars; rw [hnone] at hb; cases hb
          · exact hb)
      $$ [Hσ Hcells] with ⟨Hσ, Hcells, Hout⟩
    · iframe; unfold halves; iapply BigSepM.bigSepM_empty.2; iempintro
    imod gAuth_update _ _ _ _ _ ({ m with maps := <[base := n]> m.maps }) $$ HAm Hm
      with ⟨HAm, Hm⟩
    imod Hcl $$ %(some (base, (0 : w64))) [Hm Hout] with HΨ
    · unfold mmapRes osMeta
      rw [hn]
      ileft
      iframe Hm
      isplitr
      · ipureintro; exact ⟨rfl, hpos, by simpa [hn] using hmax⟩
      iexists f.contents
      isplitr
      · ipureintro; rw [contents_length]; exact hmo.size.symm
      iapply (cellsR_halves base 0 vf n).2 $$ Hout
    imodintro
    iexists Γb, _, Γf, Γt
    iframe
    isplitr
    · ipureintro
      rw [hst']
      refine ⟨hst' ▸ hwf', osCoh_setMaps hcoh _ _ ?_ ?_ (fun t ti hti => by
        rw [GMap.lookup_insert_ne _ _ (Ne.symm (Hnt t ti hti))]; exact hcoh.tok_meta t ti hti) (M := _)⟩
      · intro q; simp only [OsState.setProc, GMap.lookup_insert_eq_iff]; split
        · subst_vars; simp [Hml]
        · rfl
      · intro q m' hq
        simp only [OsState.setProc, GMap.lookup_insert_eq_iff] at hq
        split at hq
        · subst_vars; cases hq
          refine ⟨m, Hml, rfl, fun b len0 => ?_⟩
          simp only [OsState.setProc, GMap.lookup_insert_eq_iff]
          split
          · simp
          · exact hmo.maps b len0
        · rename_i hpq
          refine ⟨m', hq, rfl, fun b len0 => ?_⟩
          obtain ⟨f1, -, hmo1⟩ := hcoh.meta_some q m' hq
          rw [hmo1.maps b len0]
          simp only [OsState.setProc, GMap.lookup_insert_eq_iff]
          split
          · subst_vars; rw [hnone]; simp only [reduceCtorEq, false_iff, Option.some.injEq]
            intro h; cases h; exact hpq rfl
          · rfl
    iapply wp_value'
    unfold mmapPost
    iapply HΦ $$ %base %(0 : w64) HΨ Hfd
  · -- failure
    imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
    · iframe
    imod Hcl $$ %(some (null, e)) [Hm] with HΨ
    · unfold mmapRes osMeta
      iright
      iframe Hm
      ipureintro; exact ⟨he, rfl, hfail _ _ e _ _ hfd Hsem he⟩
    imodintro
    iexists Γb, Γm, Γf, Γt
    iframe
    isplitr
    · ipureintro; exact ⟨hwf, hcoh⟩
    iapply wp_value'
    unfold mmapPost
    iapply HΦ $$ %null %e HΨ Hfd

/-- `mmap(nil, len, PROT_READ, MAP_SHARED[|MAP_POPULATE], fd, 0)`, with the whole of the file's
`OsMeta`, so that no change is in flight on it: on success, fresh cells at `base`, whose client
halves hold the file's bytes, then holes past its end, inside the address space; on failure,
`nil`. (With no room for the mapping, the call does not return: `wp_osMmapG`.) -/
theorem wp_osMmap (fd off len prot fl : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (hE : ↑osN ⊆ E)
    (hrd : d.readable = true) (hoff : off = 0) (hlen : 0 < len.toInt)
    (hprot : prot.toNat = PROT_READ)
    (hfl : fl.toNat = MAP_SHARED ∨ fl.toNat = MAP_SHARED + MAP_POPULATE) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osFd (L := L) fd dq d -∗ osMeta (L := L) d.ino (DFrac.own 1) (m) -∗
      (∀ base : Loc, ∀ e : w64,
        ((⌜e = 0 ∧ 0 < base.addr ∧ base.addr + len.toNat ≤ maxAddr⌝ ∗
            osMeta (L := L) d.ino (DFrac.own 1) ({ m with maps := <[base := len.toNat]> m.maps }) ∗
            ∃ bs : List w8, ⌜bs.length = m.size⌝ ∗
              cellsR base 0 len.toNat (fun i => toCellVal bs[i]?)) ∨
         (⌜e ≠ 0 ∧ base = null⌝ ∗ osMeta (L := L) d.ino (DFrac.own 1) (m))) -∗
        osFd (L := L) fd dq d -∗ Φ (PairV (#base) (#e))) -∗
      WP (ExternalOp fsExt.name "Mmap"
        (Val (PairV (#fd) (PairV (#off) (PairV (#len) (PairV (#prot) (#fl))))))) @ s; E {{ Φ }} := by
  iintro #Hinv Hfd Hm HΦ
  iapply wp_osMmapG fd off len prot fl dq d m (E \ ↑osN) hE hrd hoff hlen hprot hfl (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (osMeta (L := L) d.ino (DFrac.own 1) m)
    (fun base e => mmapRes (L := L) (fun _ => True) d len m (some (base, e))) Φ $$ Hinv [] [HΦ]
    Hfd Hm
  · imodintro
    iintro Hm
    imodintro
    iframe Hm
    iintro %r Hr
    imodintro
    rcases r with _ | ⟨base, e⟩
    · unfold mmapRes mmapPost; iexact Hr
    · unfold mmapPost; iexact Hr
  · iintro %base %e Hr Hfd
    iapply HΦ $$ [Hr] Hfd
    unfold mmapRes
    icases Hr with (⟨%he, Hm, Hc⟩ | ⟨%he, Hm⟩)
    · ileft; iframe; ipureintro; exact he
    · iright; iframe; ipureintro; exact ⟨he.1, he.2.1⟩

/-- `munmap` of a whole mapping (`unix.Munmap(b)`), with the whole of the file's `OsMeta` and
the client halves of all the mapping's cells. On success the mapping and its cells are gone; on
failure, it may be gone, or still there, with its cells back. -/
theorem wp_osMunmap (base : Loc) (len cap : w64) (p : Ino) (m : OsMeta) (n : Nat)
    (vf : Nat → val) (hE : ↑osN ⊆ E) (hb : m.maps !! base = some n) (hlen : len.toNat = n)
    (hcap : cap.toNat = n) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osMeta (L := L) p (DFrac.own 1) (m) -∗ cellsR base 0 n vf -∗
      (∀ e : w64,
        ((⌜e = 0⌝ ∗ osMeta (L := L) p (DFrac.own 1) ({ m with maps := GMap.delete base m.maps })) ∨
         (⌜e ≠ 0⌝ ∗
           (osMeta (L := L) p (DFrac.own 1) ({ m with maps := GMap.delete base m.maps }) ∨
            (osMeta (L := L) p (DFrac.own 1) (m) ∗ cellsR base 0 n vf)))) -∗ Φ (#e)) -∗
      WP (ExternalOp fsExt.name "Munmap" (Val (PairV (#base) (PairV (#len) (#cap))))) @ s; E
        {{ Φ }} := by
  iintro #Hinv Hm Hc HΦ
  iapply wp_os_step "Munmap" _ Φ (by simp [val.isPanic]) hE (by simp [DataOp]) $$ Hinv
  iintro %st %Γb %Γm %Γf %Γt %h Hw
  unfold osWorld
  icases Hw with ⟨%Hwc, HAb, HAm, HAf, HAt, Htok, Hcells, Hσ⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  unfold osMeta
  icases gAuth_lookup _ _ _ _ _ _ $$ HAm Hm with %Hml
  icases tokRes_meta_whole _ $$ Htok Hm with %Hnt
  icases cellsRes_lookup h _ $$ Hσ Hcells with %Hag
  obtain ⟨f, hf, hmo⟩ := coh_meta hcoh Hml
  have hnt := noInfl_of_noTok hcoh Hnt
  have hnoI : ∀ i, ¬ InflightAt st p i := by
    rintro i ⟨t, c, ht, hcp, -⟩; exact hnt t c ht hcp
  have hbase : st.proc.maps !! base = some ⟨p, n⟩ := (hmo.maps base n).1 hb
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, h, st, ⟨base, len, cap, ⟨p, n⟩, rfl, hbase, hlen, hcap,
      .inr ⟨1, by decide, rfl, .inl rfl⟩⟩, mapsFresh_same rfl, heapRendered_same hwf rfl rfl Hag⟩
  inext
  iintro %e' %h' %st' %Hst
  obtain ⟨Hst, Hfr, Hr⟩ := Hst
  simp only [IsFsStep] at Hst
  obtain ⟨base', len', cap', m0, hv, hm0, -, -, hres⟩ := Hst
  injection hv with h1 h2; injection h2 with h3 h4
  cases go.intoVal_inj h1
  rw [hbase] at hm0; cases hm0
  -- the state without the mapping
  have hunmap : ∀ st1 : OsState, st1 = (st.setProc { st.proc with
      maps := GMap.delete base st.proc.maps, mapDesc := GMap.delete base st.proc.mapDesc }) →
      OsWf st1 ∧ OsCoh st1 Γb (<[p := { m with maps := GMap.delete base m.maps }]> Γm) Γf Γt ∧
      (HeapRendered st st1 h h' → MapsFresh st st1 h →
        (naHeapCtx tls h ∗ cellsRes (GF := GF) (cellView st) ∗ cellsR base 0 n vf ⊢
          |==> (naHeapCtx tls h' ∗ cellsRes (cellView st1)))) := by
    intro st1 hst1
    have hT : ((List.range n).map (fun (k : Nat) => base +ₗ (k : Int))).Nodup := by
      unfold List.Nodup; rw [List.pairwise_map]
      exact List.nodup_range.imp (fun {a b} hab he => hab (by have := loc_add_inj _ he; omega))
    have hmemT : ∀ l, l ∈ (List.range n).map (fun (k : Nat) => base +ₗ (k : Int)) ↔
        ∃ k, k < n ∧ l = base +ₗ (k : Int) := by
      intro l; simp only [List.mem_map, List.mem_range]; constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    have hwf1 : OsWf st1 := by
      rw [hst1]
      refine { hwf with maps := fun b m1 h1 => ?_, maps_disj := fun b1 m1 b2 m2 h1 h2 => ?_ }
      · simp only [OsState.setProc, GMap.lookup_delete_iff] at h1; split at h1
        · cases h1
        · exact hwf.maps b m1 h1
      · simp only [OsState.setProc, GMap.lookup_delete_iff] at h1 h2; split at h1
        · cases h1
        · split at h2
          · cases h2
          · exact hwf.maps_disj b1 m1 b2 m2 h1 h2
    -- a cell of the mapping is mapped by no other
    have hother : ∀ k, k < n → ∀ q j, ¬ MapsTo st1 (base +ₗ (k : Int)) q j := by
      rintro k hk q j ⟨b, m1, h1, -, hj, he⟩
      rw [hst1] at h1
      simp only [OsState.setProc, GMap.lookup_delete_iff] at h1; split at h1
      · cases h1
      · rename_i hne
        have hd := hwf.maps_disj b m1 base ⟨p, n⟩ h1 hbase (fun e => hne e.symm)
        have : base.addr + k = b.addr + j := by simpa [Loc.add] using congrArg Loc.addr he
        simp at hd; omega
    refine ⟨hwf1, ?_, fun Hr Hfr => ?_⟩
    · rw [hst1]
      refine osCoh_setMaps hcoh _ _ ?_ ?_ (fun t ti hti => by
        rw [GMap.lookup_insert_ne _ _ (Ne.symm (Hnt t ti hti))]; exact hcoh.tok_meta t ti hti) (M := _)
      · intro q; simp only [OsState.setProc, GMap.lookup_insert_eq_iff]; split
        · subst_vars; simp [Hml]
        · rfl
      · intro q m' hq
        simp only [OsState.setProc, GMap.lookup_insert_eq_iff] at hq
        split at hq
        · subst_vars; cases hq
          refine ⟨m, Hml, rfl, fun b len0 => ?_⟩
          simp only [OsState.setProc, GMap.lookup_delete_iff]
          split
          · simp
          · exact hmo.maps b len0
        · rename_i hpq
          refine ⟨m', hq, rfl, fun b len0 => ?_⟩
          obtain ⟨f1, -, hmo1⟩ := hcoh.meta_some q m' hq
          rw [hmo1.maps b len0]
          simp only [OsState.setProc, GMap.lookup_delete_iff]
          split
          · subst_vars; rw [hbase]; simp only [reduceCtorEq, iff_false, Option.some.injEq]
            intro h; cases h; exact hpq rfl
          · rfl
    · iintro ⟨Hσ, Hcells, Hc⟩
      ihave Hc := (cellsR_halves base 0 vf n).1 $$ Hc
      imod cells_step st st1 h h' _ (mkCellsR base vf 0 n) ∅ hwf hwf1 Hr Hfr
        (fun b m1 h1 => by
          rw [hst1] at h1; simp only [OsState.setProc, GMap.lookup_delete_iff] at h1; split at h1
          · cases h1
          · exact .inr h1)
        hT
        (fun l hl => by
          obtain ⟨k, hk, rfl⟩ := (hmemT l).1 hl; exact .inl ⟨p, k, base, _, hbase, rfl, hk, rfl⟩)
        (fun l v hl => by
          have hl0 := hl
          rw [lookup_mkCellsR] at hl0
          split at hl0
          · rename_i hc
            obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ l = base +ₗ (k : Int) :=
              ⟨(l.addr - base.addr).toNat, by omega,
                by cases l; cases base; simp [Loc.add] at hc ⊢; omega⟩
            refine ⟨(hmemT _).2 ⟨k, hk, rfl⟩, cellByte st p k, ?_⟩
            rw [cellView_mapsTo hwf ⟨base, _, hbase, rfl, hk, rfl⟩]
            simp [hnoI]
          · cases hl0)
        (fun l v h => by simp at h)
        (fun l hl hc => by
          obtain ⟨k, hk, rfl⟩ := (hmemT l).1 hl
          rw [lookup_mkCellsR, dif_pos (by simp [Loc.add]; omega)] at hc; cases hc)
        (fun l hl _ x hx => by
          obtain ⟨k, hk, rfl⟩ := (hmemT l).1 hl
          obtain ⟨q, j, hqj⟩ := mapped_of_cellView hx
          exact absurd hqj (hother k hk q j))
        (fun l hl => by
          apply cellView_lookup_congr hwf hwf1 (by rw [hst1]; rfl) (by rw [hst1]; rfl)
          intro q i
          constructor
          · rintro ⟨b, m1, h1, hp, hi, rfl⟩
            rw [hst1] at h1; simp only [OsState.setProc, GMap.lookup_delete_iff] at h1; split at h1
            · cases h1
            · exact ⟨b, m1, h1, hp, hi, rfl⟩
          · rintro ⟨b, m1, h1, hp, hi, rfl⟩
            refine ⟨b, m1, ?_, hp, hi, rfl⟩
            rw [hst1]
            by_cases hbb : base = b
            · subst hbb; rw [hbase] at h1; cases h1
              exact absurd ((hmemT _).2 ⟨i, hi, rfl⟩) hl
            · exact (GMap.lookup_delete_ne _ hbb).trans h1)
        $$ [Hσ Hcells Hc] with ⟨Hσ, Hcells, -⟩
      · iframe
      imodintro; iframe
  have hdone : ∀ e : w64, ∀ st1 : OsState, st1 = (st.setProc { st.proc with
      maps := GMap.delete base st.proc.maps, mapDesc := GMap.delete base st.proc.mapDesc }) →
      HeapRendered st st1 h h' → MapsFresh st st1 h →
      (gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γb Γb ∗
        gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γm Γm ∗
        gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γf Γf ∗
        gAuth (gooseOsGS (L := L)) (gooseOsGS (L := L)).γt Γt ∗ tokRes (gooseOsGS (L := L)) Γt ∗
        cellsRes (cellView st) ∗ naHeapCtx tls h ∗
        gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γm p (DFrac.own 1) (m) ∗
        cellsR base 0 n vf ∗
        (gElem (gooseOsGS (L := L)) (gooseOsGS (L := L)).γm p (DFrac.own 1)
          ({ m with maps := GMap.delete base m.maps }) -∗ Φ (#e)) ⊢
      |==> ∃ Γb' Γm' Γf' Γt', osWorld (L := L) st1 Γb' Γm' Γf' Γt' h' ∗
        WP (Val (#e)) @ s; E {{ Φ }}) := by
    intro e st1 hst1 Hr Hfr
    obtain ⟨hwf1, hcoh1, hheap⟩ := hunmap st1 hst1
    iintro ⟨HAb, HAm, HAf, HAt, Htok, Hcells, Hσ, Hm, Hc, HΦe⟩
    imod gAuth_update _ _ _ _ _ ({ m with maps := GMap.delete base m.maps }) $$ HAm Hm
      with ⟨HAm, Hm⟩
    imod hheap Hr Hfr $$ [Hσ Hcells Hc] with ⟨Hσ, Hcells⟩
    · iframe
    imodintro
    iexists Γb, _, Γf, Γt
    unfold osWorld
    iframe
    isplitr
    · ipureintro; exact ⟨hwf1, hcoh1⟩
    iapply wp_value'
    iapply HΦe $$ Hm
  unfold osWorld at hdone
  rcases hres with ⟨hst1, rfl⟩ | ⟨e, he, rfl, hst1 | hst1⟩
  · iapply hdone 0 st' hst1 Hr Hfr
    iframe
    iintro Hm; iapply HΦ; ileft; iframe; ipureintro; rfl
  · subst hst1
    imod cells_same hwf hwf Hr Hfr rfl rfl $$ [Hσ Hcells] with ⟨Hσ, Hcells⟩
    · iframe
    imodintro
    iexists Γb, Γm, Γf, Γt
    iframe
    isplitr
    · ipureintro; exact ⟨hwf, hcoh⟩
    iapply wp_value'
    iapply HΦ
    iright; iframe; isplitr
    · ipureintro; exact he
    iright; iframe
  · iapply hdone e st' hst1 Hr Hfr
    iframe
    iintro Hm; iapply HΦ; iright
    isplitr [Hm]
    · ipureintro; exact he
    ileft; iframe


/-- A mapped cell the client holds part of shows the byte it maps, while the client holds a
fraction of that byte: a load through the mapping reads the page cache. -/
theorem osCell_agree (e : Expr) (htv : toVal e = none) (p : Ino) (dqm : DFrac) (m : OsMeta)
    (base : Loc) (len i : Nat) (hb : m.maps !! base = some len) (hi : i < len) (dqb : DFrac)
    (x : ByteG) (dqc : DFrac) (v : val) (hE : ↑osN ⊆ E) (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ osMeta (L := L) p dqm (m) -∗ osByte (L := L) p i dqb x -∗
      heapPointsto (base +ₗ (i : Int)) dqc v -∗
      (⌜v = LitV (LitByte x.1)⌝ -∗ osMeta (L := L) p dqm (m) -∗ osByte (L := L) p i dqb x -∗
        heapPointsto (base +ₗ (i : Int)) dqc v -∗ WP e @ s; E {{ Φ }}) -∗
      WP e @ s; E {{ Φ }} := by
  iintro #Hinv Hm Hb Hc HΦ
  iapply wp_ext_acc (X := fsExt) e Φ htv
  iintro %σ %g Hl Hg
  icases (os_local_ctx_eq σ).mp $$ Hl with ⟨%HenvL, Hl⟩
  unfold osCtx osCtxF
  icases Hl with ⟨⟨%Γb, %Γm, %Γf, %Γt, %Hwc, HAb, HAm, HAf, HAt, Htok, Hv⟩, Hns, Hof⟩
  obtain ⟨hwf, hcoh⟩ := Hwc
  unfold osInv
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%cv, %n, Hv', Hcells⟩
  icases gVar_agree _ _ _ _ _ $$ Hv Hv' with %Heq
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, rfl⟩ := Heq
  unfold osMeta osByte
  icases gAuth_lookup _ _ _ _ _ _ $$ HAm Hm with %Hml
  icases gAuth_lookup _ _ _ _ _ _ $$ HAb Hb with %Hbl
  icases tokRes_byte_free _ hcoh Hbl $$ Htok Hb with %Hn
  obtain ⟨f, hf, hmo⟩ := coh_meta hcoh Hml
  have hmt : MapsTo σ (base +ₗ (i : Int)) p i := ⟨base, ⟨p, len⟩, (hmo.maps base len).1 hb, rfl, hi, rfl⟩
  have hcv := cellView_mapsTo hwf hmt
  rw [cellByte_noinfl hf Hn] at hcv
  obtain ⟨f1, hf1, hbx, hx, -⟩ := hcoh.bytes p i x Hbl
  rw [hf] at hf1; cases hf1
  rw [contents_getElem?_of_lt hbx, ← hx] at hcv
  unfold cellsRes
  icases BigSepM.bigSepM_lookup_acc (Φ := fun l (x : Option w8 × Bool) =>
    heapPointsto l (cellFrac x.2) (toCellVal x.1)) hcv $$ Hcells with ⟨Hl, Hcl⟩
  icombine Hl Hc gives %Hvv
  ihave Hcells := Hcl $$ Hl
  imod Hclose $$ [Hv' Hcells] with -
  · inext; iexists (cellView σ), (GMap.size σ.proc.inflight); iframe
  imodintro
  isplitl [HAb HAm HAf HAt Htok Hv Hns Hof]
  · iapply (os_local_ctx_eq σ).mpr
    isplitl []
    · ipureintro; first | exact HenvL | (rw [fsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (by assumption)]; exact HenvL) | (rw [isFsStep_env (‹FsStepV _ _ _ _ _ _ _ _ _›).1]; exact HenvL)
    unfold osCtx osCtxF
    iframe Hns Hof
    iexists Γb, Γm, Γf, Γt
    iframe
    ipureintro; exact ⟨hwf, hcoh⟩
  iframe Hg
  iapply HΦ $$ %Hvv.2.symm Hm Hb Hc

end specs

end Fs
end Perennial

end
