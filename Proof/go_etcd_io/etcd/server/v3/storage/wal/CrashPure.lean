/- Lean-first (no Rocq counterpart).

# The WAL's crash, pure part (`notes/wal-fsext-plan.md`, §2.2; W1 log)

`crashTo_start`: one WAL's `CrashTo` (what its crash condition gives for a crash) gives its crashed
state (`walCrash d (some d')`, or the WAL gone) and the next generation's layout `lay'` with the
static relation over the crashed tree: the cuts kept, the segments from the first kept on with their
crashed files' start resources (`initMeta`, every byte durable), the last file's image as the bytes
under its stream, nothing appended (`wr = so = z0`, the stream's end).

W1 does not enter here: `CrashTo` is the conclusion of the crash condition `CrashOk`, which takes W1
over the ghost candidates (`W1G`, from W1 over the state by `w1G_of_W1`). The "accepted frames are
the intended frames" step is in the proofs of `CrashOk` (each operation's, and the start's).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SegPre
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Inv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section crashpure
variable [GooseExts]

/-- A kept segment, with its crashed file's start resources. -/
def newSeg (fo : Ino → Option Fs.OsFile) (g : SegG) : SegG :=
  match fo g.ino with
  | some f => { g with om := initMeta f, bs := f.contents.map durB }
  | none => g

theorem newSeg_some {fo : Ino → Option Fs.OsFile} {g : SegG} {f : Fs.OsFile}
    (h : fo g.ino = some f) :
    newSeg fo g = { g with om := initMeta f, bs := f.contents.map durB } := by
  simp [newSeg, h]

theorem newSeg_ino (fo : Ino → Option Fs.OsFile) (g : SegG) : (newSeg fo g).ino = g.ino := by
  unfold newSeg; split <;> rfl

theorem newSeg_name (fo : Ino → Option Fs.OsFile) (g : SegG) : (newSeg fo g).name = g.name := by
  unfold newSeg; split <;> rfl

/-- **The next generation's layout** after a crash keeping the segments from the `q`-th on, the
last segment's stream `z` bytes long. -/
def crashLay (fo : Ino → Option Fs.OsFile) (lay : WalLay) (q z : Nat) (t : List WalRec)
    (p : List (WalOpG WalEnt)) : WalLay :=
  { lay with
    first := lay.first + q
    segs := (lay.segs.drop q).map (newSeg fo)
    old := (lay.segs.getLast?.map (fun g => imgOf (fo g.ino))).getD []
    wr := z
    so := z
    z0 := z
    tgt := t
    pre := p }

open Classical in
/-- (TORN) **The next generation's pre-crash history**: the layout's while nothing was appended, else the
history. -/
def crashPre (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : List (WalOpG WalEnt) :=
  if NoAppend C Mr d lay then lay.pre else d.H

/-- (TORN, I-W) **A crash's target is pinned in the next generation's pre-crash history** (codex-1's `crashPin`,
#92 7677494578): kept from the old target (`TgtPre`) while nothing was appended, else the last segment's records past
the image (`lastSegRecs_pinned`). -/
theorem crashPin {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    {I : List (WalOpG WalEnt)} (hIp : I <+: d.H) (hcI : ∀ b ∈ lay.cuts, b ≤ I.length)
    (hpin : NoAppend C Mr d lay → TgtPre Mr d lay)
    (y : WalRec) (hy : y ∈ crashTgtR C Mr d lay I) :
    walNzH I <+: walNzH (crashPre C Mr d lay) ∧ pinned Mr I (crashPre C Mr d lay) y := by
      have hnI := walNzH_prefix hIp
      by_cases hna : NoAppend C Mr d lay
      · rw [crashTgtR_noApp hna] at hy
        have hy' : y ∈ lay.tgt := by
          unfold oldTgt at hy; split at hy
          · cases hy
          · exact hy
        obtain ⟨hp, hr⟩ := hpin hna y hy'
        unfold crashPre; rw [if_pos hna]
        exact ⟨hnI.trans hp, pinned_prefix hIp hr⟩
      · rw [crashTgtR_app hna] at hy
        unfold crashTgtL at hy
        rw [if_neg (show ¬ (lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length) from hna)] at hy
        unfold crashPre; rw [if_neg hna]
        obtain ⟨Y, hY⟩ := hIp
        have e : (d : WalDur) = { d with H := I ++ Y } := by rw [hY]
        have hs := (lastSegRecs_pinned C Mr d lay.cuts I hcI Y).2
        rw [← e, hY] at hs
        exact ⟨hnI, hs y hy⟩

theorem contents_length (f : Fs.OsFile) : f.contents.length = f.size := by
  simp [Fs.OsFile.contents]

/-- A file listed by a directory of the tree is named in it. -/
theorem named_of_mem_walInos {m : Tree} {J i : Ino} (h : i ∈ walInos (entsOf m J)) :
    Named m i := by
  unfold walInos at h
  obtain ⟨b, -, hb⟩ := List.mem_filterMap.1 h
  cases hm : m !! J with
  | none =>
    have : entsOf m J !! b = none := by simp [entsOf, hm]
    rw [this] at hb; cases hb
  | some D =>
    have he : entsOf m J = D := by simp [entsOf, hm]
    rw [he] at hb
    refine ⟨J, b, ?_⟩
    unfold Tree.entry
    rw [hm]
    simp only [Option.bind_some]
    split at hb
    · rename_i i' hi; cases hb; exact hi
    · cases hb

theorem walImg_length_ge {E : Type} {H I : List (WalOpG E)} {n : Nat} (h : walImg H n I) :
    n ≤ I.length := by
  obtain ⟨j, h1, h2, rfl | ⟨_, _, _, _, _, rfl⟩⟩ := h <;> simp <;> omega

/-- **The WAL state's crash relation with whole operations** (etcd_safe P8, D6-T5): `walStCrash`, and
every surviving WAL's new history is a prefix of its old one at or past its synced mark (`walImgS`):
what the WAL's crash proves since the torn-`Save` fix, narrower than the trusted `walImg` (which still
allows a torn `Save`). -/
def walStCrashS (s s' : AbsDiskState) : Prop :=
  walStCrash s s' ∧
    ∀ dir d d', s.wal !! dir = some d → s'.wal !! dir = some d' → walImgS d.H d.m d'.H

/-- A WAL with an empty history has no cut and one segment, the first. -/
theorem WalAbsD.segs_of_nil {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    {ents : Ents} (habs : WalAbsD C Mr d lay ents) (hH : d.H = []) :
    lay.cuts = [] ∧ lay.segs.length = 1 ∧ lay.first = 0 := by
  have hc : lay.cuts = [] := by
    cases hc : lay.cuts with
    | nil => rfl
    | cons b t =>
      exfalso
      have hb : b ∈ lay.cuts := by rw [hc]; exact List.mem_cons_self ..
      have hpos := habs.cutPos b hb
      have hlen : (histM d).length = 0 := by simp [histM, hH]
      rcases habs.cuts.1 b hb with h0 | ⟨h, es, hget, -⟩ | ⟨m, al, hget⟩
      · omega
      · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
      · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  have h2 := habs.cuts.2.2
  rw [hc] at h2
  have hne : lay.segs.length ≠ 0 := fun h => habs.nonempty (List.eq_nil_of_length_eq_zero h)
  simp only [List.length_nil] at h2
  exact ⟨hc, by omega, by omega⟩

/-- **F-Z across a crash, the last segment's bytes past its stream** (the image a crash leaves of
the last segment `g`, `FileCrashedR` of its half): given F-Z (`TailZeros`), every byte of the crashed
file past the stream is zero. An exact tail's are `old`'s (unwritten, `ByteOk`) or zero; a window's,
`old`'s or a resize's zero (`WinCands`). -/
theorem crash_tail_zeros {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    {g : SegG} {f : Fs.OsFile} (habs : WalAbsD C Mr d lay ents) (hg : lay.segs.getLast? = some g)
    (hZ : TailZeros lay) (hfc : FileCrashedR g.om [(0, DFrac.own (1 : Qp).half, g.bs)] (some f)) :
    ∀ b, (segStream C Mr d lay.cuts lay.cuts.length).length ≤ b → b < f.size → f.cache b = 0 := by
  intro b hbS hb
  obtain ⟨-, -, hfhi, hrun, hzfc, htc⟩ := hfc f rfl
  obtain ⟨hm1, -, -, hm4, -⟩ := habs.metas g (List.mem_of_getLast? hg)
  have hold0 : lay.z0 ≤ b → lay.old.getD b 0 = 0 := fun hzb => by
    by_cases hbo : b < lay.old.length
    · exact hZ b hzb hbo
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  by_cases hx : SegExact g
  · obtain ⟨hso, hwr, hlen, -, hbytes, hz0, -, -⟩ := (habs.last g hg).1 hx
    generalize segStream C Mr d lay.cuts lay.cuts.length = S at hbS hwr hbytes
    have hbg : b < g.bs.length := by have := hx.2; omega
    rcases hrun (0, DFrac.own (1 : Qp).half, g.bs) (List.mem_singleton_self _) b hbg
      (by simp only [Nat.zero_add]; exact hb) with ⟨s, hs⟩ | ⟨-, h0⟩
    · simp only [Nat.zero_add] at hs
      have hB := hbytes b (g.bs[b]'hbg) (List.getElem?_eq_getElem hbg)
      rw [show decide (b < lay.so) = false by simp; omega,
        show decide (b < S.length) = false by simp; omega] at hB
      simp only [ByteOk, Bool.false_eq_true, ite_false] at hB
      obtain ⟨ex, h1, -, h3, -⟩ := hB
      rw [show ex = [] by simpa using h3] at h1
      rw [h1, List.mem_singleton] at hs
      simp only [Prod.mk.injEq] at hs
      rw [hs.1]; exact hold0 (by omega)
    · simpa using h0
  · obtain ⟨⟨hso, hwr, -, -, -, hz0, -, -, hhiX, hshape⟩, -⟩ := (habs.last g hg).2 hx
    generalize segStream C Mr d lay.cuts lay.cuts.length = S at hbS hwr hshape
    have hbX : b < (segBytesX g).length := by omega
    have hq : ∀ q ∈ ((segBytesX g).getD b (0, [])).2, q.1 = 0 := by
      intro q hq
      rcases hshape b (by omega) hbX q hq with h | ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; exact hold0 (by omega)
      · exact h
      · omega
    by_cases hbg : b < g.bs.length
    · rcases hrun (0, DFrac.own (1 : Qp).half, g.bs) (List.mem_singleton_self _) b hbg
        (by simp only [Nat.zero_add]; exact hb) with ⟨s, hs⟩ | ⟨-, h0⟩
      · simp only [Nat.zero_add] at hs
        refine hq (f.cache b, s) ?_
        rw [segBytesX_getD_lt hbg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbg,
          Option.getD_some]
        exact hs
      · simpa using h0
    · have hy := segBytesX_getElem?_ge (g := g) (by omega) (List.getElem?_eq_getElem hbX)
      rcases OsMeta.pc_some hy.2 with ht | ⟨z, hz, hzb, -⟩
      · rcases htc b _ (by omega) ht hb with ⟨s, hs⟩ | ⟨-, h0⟩
        · refine hq (f.cache b, s) ?_
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbX, Option.getD_some]
          exact hs
        · exact h0
      · exact hzfc z hz b hzb hb

/-- **The torn record survives the crash of the handle below `lo`** (#92 7677838146, the non-return route;
`TornHandle`): every byte of the crashed file in `[z0, lo)` is the handle's value there (`ByteOk` below `lo`, in an
exact tail and in a window alike, `WalAbsD.lastWin`: a byte past the stream is never written, so its one candidate is
its value), the file at least `lo` long (`FileCrashedR`), so the reader of the crashed file from `z0` meets the
`Type`-0 record the reader of the handle's bytes below `lo` met there (`walDecodeFrom_congr_ge`, `TornAt.of_take`). -/
theorem crash_tail_tornH {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    {g : SegG} {f : Fs.OsFile} {c : w32} (habs : WalAbsD C Mr d lay ents) (hg : lay.segs.getLast? = some g)
    (hfc : FileCrashedR g.om [(0, DFrac.own (1 : Qp).half, g.bs)] (some f))
    (hz : lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length)
    (ht : TornAt C ((g.bs.take g.om.lo).map (·.1)) lay.z0 c) :
    TornAt C f.contents lay.z0 c := by
  obtain ⟨-, hflo, -, hrun, -, -⟩ := hfc f rfl
  obtain ⟨hso, hwr, -, -, hbytes, -, -, -, -⟩ := habs.lastWin g hg
  have hlob : g.om.lo ≤ g.bs.length := (habs.metas g (List.mem_of_getLast? hg)).2.2.1
  generalize segStream C Mr d lay.cuts lay.cuts.length = S at hz hwr hbytes
  -- every byte of the crashed file in `[z0, lo)` is the handle's value
  have hv : ∀ b, lay.z0 ≤ b → (hb : b < g.om.lo) → f.cache b = (g.bs[b]'(by omega)).1 := by
    intro b hzb hb
    have hbg : b < g.bs.length := by omega
    have hB := hbytes b (g.bs[b]'hbg) (List.getElem?_eq_getElem hbg) hb
    rw [show decide (b < lay.so) = false by simp; omega,
      show decide (b < S.length) = false by simp; omega,
      show decide (b < lay.wr) = false by simp; omega] at hB
    simp only [ByteOk, Bool.false_eq_true, ite_false] at hB
    obtain ⟨ex, h1, -, h3, h4⟩ := hB
    rw [show ex = [] by simpa using h3] at h1
    rcases hrun (0, DFrac.own (1 : Qp).half, g.bs) (List.mem_singleton_self _) b hbg
      (by simp only [Nat.zero_add]; omega) with ⟨s, hs⟩ | ⟨hl, -⟩
    · simp only [Nat.zero_add] at hs
      rw [h1, List.mem_singleton] at hs
      simp only [Prod.mk.injEq] at hs
      rw [hs.1, h4]
    · simp only [Nat.zero_add] at hl; omega
  have hlen : (f.contents.take g.om.lo).length = ((g.bs.take g.om.lo).map (·.1)).length := by
    simp only [List.length_take, List.length_map, contents_length]; omega
  have hq : ∀ q, lay.z0 ≤ q →
      (f.contents.take g.om.lo).drop q = ((g.bs.take g.om.lo).map (·.1)).drop q := by
    intro q hq
    apply List.ext_getElem (by simp only [List.length_drop]; omega)
    intro i h1 h2
    simp only [List.length_drop, List.length_take, contents_length] at h1
    simp only [List.getElem_drop, List.getElem_take, List.getElem_map]
    have hb : q + i < f.size := by omega
    have e1 := contents_getD f (q + i) hb
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [contents_length]; exact hb),
      Option.getD_some] at e1
    rw [e1, hv (q + i) (by omega) (by omega)]
  apply TornAt.of_take (t := g.om.lo)
  unfold TornAt at ht ⊢
  rw [walDecodeFrom_congr_ge C true lay.z0 c hlen hq]
  exact ht

/-- **A boot layout's handle is torn where the layout is** (T3 non-return): at a generation's start the last segment is
exact, its bytes `old`'s, durable (`WalsStart`), so `TornHandle` is `TailTorn`'s second conjunct. -/
theorem tornHandle_of_boot {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    (hl : ∀ g, lay.segs.getLast? = some g → g.bs = lay.old.map durB ∧ SegExact g)
    (ht : TailTorn C Mr d lay) : TornHandle C Mr d lay := by
  intro g hg
  obtain ⟨hbs, hx⟩ := hl g hg
  have e : (lay.old.map durB).map (·.1) = lay.old := by
    rw [List.map_map]; exact (List.map_congr_left (fun x _ => rfl)).trans (List.map_id _)
  rw [hx.1, List.take_length, hbs, e]
  exact ht.2

/-- **One WAL across a crash**: from its static relation and the `CrashTo` its crash condition
gives, the WAL gone (only if not `named`, its name absent), or its crashed state `d'` and the next
generation's layout. -/
theorem crashTo_start (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) (ents : Ents)
    (m' : Tree) (fo : Ino → Option Fs.OsFile)
    (habs : WalAbsD C Mr d lay ents)
    (hfo : ∀ g ∈ lay.segs, Named m' g.ino → (fo g.ino).isSome)
    (hct : CrashTo C Mr d lay m' fo) :
    (d.named = false ∧ m'.entry lay.jr lay.nm = none) ∨
    ∃ (d' : WalDur) (lay' : WalLay), (walCrash d (some d') ∧ walImgS d.H d.m d'.H) ∧
      lay'.jr = lay.jr ∧ lay'.nm = lay.nm ∧
      m'.entry lay.jr lay.nm = some (.dir lay'.j) ∧
      WalAbsD C Mr d' lay' (entsOf m' lay'.j) ∧
      RecsFit C (recsOfSegs C Mr d'.metadata (segsOf (histM d') lay'.cuts)) ∧
      lay'.wr = lay'.so ∧ lay'.wr = lay'.z0 ∧
      lay'.z0 = (segStream C Mr d' lay'.cuts lay'.cuts.length).length ∧
      (∀ g, lay'.segs.getLast? = some g → g.bs = lay'.old.map durB ∧ SegExact g) ∧
      (lay'.segs.map (·.ino)).Sublist (lay.segs.map (·.ino)) ∧
      (∀ g ∈ lay'.segs, g.ino ∈ lay.segs.map (·.ino) ∧
        ∃ f, fo g.ino = some f ∧ g.om = initMeta f ∧ g.bs = f.contents.map durB) ∧
      lay'.j = lay.j ∧ (∀ g ∈ lay'.segs, ∃ g1 ∈ lay.segs, g1.name = g.name ∧ g1.ino = g.ino) ∧
      lay'.pre = crashPre C Mr d lay ∧
      (d.H = [] → TailZeros lay →
        (∀ g, lay.segs.getLast? = some g →
          FileCrashedR g.om [(0, DFrac.own (1 : Qp).half, g.bs)] (fo g.ino)) →
        TailZeros lay') ∧
      (d.m = d.H.length → TailTorn C Mr d lay → TornHandle C Mr d lay →
        (∀ g, lay.segs.getLast? = some g →
          FileCrashedR g.om [(0, DFrac.own (1 : Qp).half, g.bs)] (fo g.ino)) →
        d'.H = d.H ∧ TailTorn C Mr d' lay') := by
  rcases hct with hl | ⟨q, I, hent, hq, hinos, himg, hlastI, hpur, hint, hlast⟩
  · exact Or.inl hl
  right
  have hsorted := habs.cuts.2.1
  have hcm : segStart lay.cuts lay.cuts.length ≤ d.m := habs.lastSynced
  have himgM : walImgS (histN d.H) d.m (histN I) := walImgS_histN himg
  obtain ⟨htI, hpI⟩ := walImg_segPre Mr himgM hcm
  -- the kept segments' files
  have hsome : ∀ g ∈ lay.segs.drop q, ∃ f, fo g.ino = some f := by
    intro g hg
    have hn : Named m' g.ino := by
      apply named_of_mem_walInos (J := lay.j)
      rw [hinos]; exact List.mem_map_of_mem hg
    have := hfo g (List.mem_of_mem_drop hg) hn
    exact Option.isSome_iff_exists.1 this
  have hne : lay.segs ≠ [] := by intro h; rw [h] at hq; simp at hq
  obtain ⟨g0, hg0⟩ : ∃ g0, lay.segs.getLast? = some g0 := by
    cases h : lay.segs.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
    | some g0 => exact ⟨g0, rfl⟩
  have hg0d : g0 ∈ lay.segs.drop q := by
    have : (lay.segs.drop q).getLast? = some g0 := by
      rw [List.getLast?_drop, ite_eq_right (by omega), hg0]
    exact List.mem_of_getLast? this
  obtain ⟨f0, hf0⟩ := hsome g0 hg0d
  obtain ⟨hpre0, hstop0⟩ := hlast g0 hg0
  rw [hf0] at hpre0 hstop0
  simp only [imgOf, Option.map_some, Option.getD_some] at hpre0 hstop0
  -- the new WAL and layout
  let d' : WalDur := { d with
    H := I
    cut := segStart lay.cuts (lay.first + q)
    unl := min d.unl I.length
    pur := min d.pur I.length }
  let S := segStream C Mr d' lay.cuts lay.cuts.length
  have hS : S = segStream C Mr { d with H := I } lay.cuts lay.cuts.length := rfl
  have hold : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).old = f0.contents := by
    simp [crashLay, hg0, hf0, imgOf]
  have hmem : ∀ g ∈ (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs, ∃ g1 ∈ lay.segs.drop q, ∃ f,
      fo g1.ino = some f ∧ g = { g1 with om := initMeta f, bs := f.contents.map durB } := by
    intro g hg
    obtain ⟨g1, hg1, rfl⟩ := List.mem_map.1 hg
    obtain ⟨f, hf⟩ := hsome g1 hg1
    exact ⟨g1, hg1, f, hf, newSeg_some hf⟩
  have hlast' : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs.getLast? =
      some { g0 with om := initMeta f0, bs := f0.contents.map durB } := by
    simp only [crashLay, List.getLast?_map, List.getLast?_drop, ite_eq_right (show ¬ lay.segs.length ≤ q by omega),
      hg0, Option.map_some, newSeg_some hf0]
  have hmapIno : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs.map (·.ino) = (lay.segs.drop q).map (·.ino) := by
    simp only [crashLay, List.map_map]
    exact List.map_congr_left (fun g _ => newSeg_ino fo g)
  have hmapName : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs.map (·.name) = (lay.segs.drop q).map (·.name) := by
    simp only [crashLay, List.map_map]
    exact List.map_congr_left (fun g _ => newSeg_name fo g)
  have hlenSegs : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs.length = lay.segs.length - q := by
    simp [crashLay]
  have hcutsLen := habs.cuts.2.2
  have hne' : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs ≠ [] := by
    intro h; have := congrArg List.length h; rw [hlenSegs] at this; simp at this; omega
  have hpreS : S <+: f0.contents := hpre0
  have hSlen : S.length ≤ f0.contents.length := hpreS.length_le
  refine ⟨d', crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay), ⟨Or.inr ⟨I, segStart lay.cuts (lay.first + q), walImgS_walImg himg,
    hpur, rfl⟩, himg⟩, rfl, rfl, hent, ?abs, ?fit, rfl, rfl, rfl, ?lastbs, ?sub, ?inos, rfl, ?names, rfl, ?tz, ?torn⟩
  case abs =>
    constructor
    · -- names
      refine ⟨?_, ?_⟩
      · show walInos (entsOf m' lay.j) = _
        rw [hinos, hmapIno]
      · rw [hmapName]
        exact habs.names.2.sublist ((List.drop_sublist _ _).map _)
    · -- cuts
      refine ⟨fun b hb => walCutPos_of_take (le_segStart_length hsorted b hb) htI (habs.cuts.1 b hb),
        hsorted, ?_⟩
      show lay.first + q + (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs.length = lay.cuts.length + 1
      rw [hlenSegs]; omega
    · -- name bound
      intro k g hk
      have hk' : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs[k]? = ((lay.segs.drop q)[k]?).map (newSeg fo) := by
        simp [crashLay]
      rw [hk', List.getElem?_drop] at hk
      cases hg1 : lay.segs[q + k]? with
      | none => rw [hg1] at hk; cases hk
      | some g1 =>
        rw [hg1] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        obtain ⟨sq, ix, hn, hix, hb⟩ := habs.nameBound (q + k) g1 hg1
        refine ⟨sq, ix, by rw [newSeg_name]; exact hn, hix, fun hpos => ?_⟩
        have e : lay.first + (q + k) = (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).first + k := by
          simp only [crashLay]; omega
        rw [← e]
        have := hb (by omega)
        have ht := take_of_take (segStart_le_length hsorted (lay.first + (q + k))) htI
        show walLastIdx ((histN I).take (segStart lay.cuts (lay.first + (q + k)))) + 1 ≤ ix
        rw [ht]; exact this
    · -- cut
      exact ⟨rfl, fun _ => hpur⟩
    · -- metas
      intro g hg
      obtain ⟨g1, -, f, -, rfl⟩ := hmem g hg
      simp [initMeta, contents_length, SegExact]
    · -- intact
      intro k g hk hg
      have hk' : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs[k]? = ((lay.segs.drop q)[k]?).map (newSeg fo) := by
        simp [crashLay]
      rw [hk'] at hg
      cases hg1 : (lay.segs.drop q)[k]? with
      | none => rw [hg1] at hg; cases hg
      | some g1 =>
        rw [hg1] at hg
        simp only [Option.map_some, Option.some.injEq] at hg
        subst hg
        have hg1m : g1 ∈ lay.segs.drop q := List.mem_of_getElem? hg1
        obtain ⟨f, hf⟩ := hsome g1 hg1m
        rw [hlenSegs] at hk
        have hi := hint k g1 hg1 (by omega)
        rw [hf] at hi
        simp only [imgOf, Option.map_some, Option.getD_some] at hi
        rw [newSeg_some hf]
        show f.contents.map durB = _
        rw [hi]; rfl
    · -- last
      intro g hg
      rw [hlast'] at hg
      cases hg
      refine ⟨fun _ => ?_, fun hne => absurd (by simp [SegExact, initMeta, contents_length]) hne⟩
      simp only [TailLast]
      refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_, ?_, Nat.le_refl _, ?_, ?_⟩
      · rw [hold]; simp
      · rw [hold]; exact hSlen
      · intro b x hx
        rw [hold]
        simp only [List.getElem?_map] at hx
        cases hb : f0.contents[b]? with
        | none => rw [hb] at hx; cases hx
        | some y =>
          rw [hb] at hx
          simp only [Option.map_some, Option.some.injEq] at hx
          subst hx
          unfold ByteOk
          by_cases hbS : b < S.length
          · have hbS' : b < (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).so := hbS
            simp only [hbS', decide_true, ite_true]
            have hSb : S.getD b 0 = y := by
              obtain ⟨t, ht⟩ := hpreS
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbS]
              rw [← ht, List.getElem?_append_left hbS, List.getElem?_eq_getElem hbS] at hb
              cases hb; rfl
            show durB y = durB (S.getD b 0)
            rw [hSb]
          · have hbS' : ¬ b < (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).so := hbS
            have hbS'' : ¬ b < (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).wr := hbS
            simp only [hbS', hbS'', decide_false]
            refine ⟨[], ?_, by simp, fun _ => rfl, ?_⟩ <;> simp [List.getD_eq_getElem?_getD, hb]
      · rw [hold]
        obtain ⟨t, ht⟩ := hpreS
        show S.take S.length = f0.contents.take S.length
        rw [← ht, List.take_append_of_le_length (Nat.le_refl _)]
      · intro h; exact absurd h (Nat.lt_irrefl _)
    · -- synced
      refine ⟨Nat.le_trans (walImgS_length_ge himg) (Nat.le_refl _), ?_⟩
      show (recFrames C ((segRecs C Mr { d' with H := I.take d.m } lay.cuts).getD lay.cuts.length [])).length ≤ S.length
      have hp := (segs_pre C Mr d.metadata (P := (histN I).take d.m)
        (Q := histN I) (le_segStart_length hsorted)
        (take_segPre Mr hcm).1 (take_segPre Mr hcm).2).2.2
      have e1 : histM { d' with H := I.take d.m } = (histN I).take d.m := by
        simp only [histM]; exact (histN_take I d.m).symm
      unfold segRecs
      rw [e1]
      exact (recFrames_prefix C hp).length_le
    · exact hcm
    · -- fit
      have hp := (segs_pre C Mr d.metadata (P := histN I) (Q := histN d.H)
        (le_segStart_length hsorted) htI hpI).1
      exact fun r hr => habs.fit r (hp.subset hr)
    · -- tail stop (TORN: the crash's target at the image is the new layout's)
      intro _
      apply pendStopW_oldTgt
      rw [hold]
      exact hstop0
    · exact hne'
    · exact habs.cutPos
    · -- sequence names
      intro k g hk
      have hk' : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs[k]? = ((lay.segs.drop q)[k]?).map (newSeg fo) := by
        simp [crashLay]
      rw [hk', List.getElem?_drop] at hk
      cases hg1 : lay.segs[q + k]? with
      | none => rw [hg1] at hk; cases hk
      | some g1 =>
        rw [hg1] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        obtain ⟨ix, hn⟩ := habs.seqName (q + k) g1 hg1
        refine ⟨ix, ?_⟩
        rw [newSeg_name, hn]
        simp only [crashLay]
        congr 1; omega
    · -- TORN: the new target from the pre-crash history (`TgtPre`, `crashPin`)
      intro _ y hy
      have hIp : I <+: d.H := by obtain ⟨j, -, -, rfl⟩ := himg; exact List.take_prefix _ _
      have hcI : ∀ b ∈ lay.cuts, b ≤ I.length := fun b hb =>
        Nat.le_trans (le_segStart_length hsorted b hb) hlastI
      exact crashPin hIp hcI habs.tgtPre y hy
    · -- the first segment's name (`nameZero`): `q = 0`, the first segment kept
      intro hf g hk
      have hf' : lay.first + q = 0 := by simpa [crashLay] using hf
      have hk' : (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).segs[0]? = ((lay.segs.drop q)[0]?).map (newSeg fo) := by
        simp [crashLay]
      rw [hk', List.getElem?_drop, Nat.add_zero] at hk
      cases hg1 : lay.segs[q]? with
      | none => rw [hg1] at hk; cases hk
      | some g1 =>
        rw [hg1] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        obtain ⟨sq, hn⟩ := habs.nameZero (by omega) g1 (by rw [show q = 0 by omega] at hg1; exact hg1)
        exact ⟨sq, by rw [newSeg_name, hn]⟩
  case fit =>
    have hp := (segs_pre C Mr d.metadata (P := histN I) (Q := histN d.H)
      (le_segStart_length hsorted) htI hpI).1
    exact fun r hr => habs.fit r (hp.subset hr)
  case lastbs =>
    intro g hg
    rw [hlast'] at hg
    cases hg
    refine ⟨?_, by simp [SegExact, initMeta, contents_length]⟩
    rw [hold]
  case sub =>
    rw [hmapIno]; exact (List.drop_sublist _ _).map _
  case inos =>
    intro g hg
    obtain ⟨g1, hg1, f, hf, rfl⟩ := hmem g hg
    exact ⟨List.mem_map_of_mem (f := (·.ino)) (List.mem_of_mem_drop hg1), f, hf, rfl, rfl⟩
  case names =>
    intro g hg
    obtain ⟨g1, hg1, f, hf, rfl⟩ := hmem g hg
    exact ⟨g1, List.mem_of_mem_drop hg1, rfl, rfl⟩
  case tz =>
    -- an empty history: the image is the history, the stream the old one
    intro hH hZ hfc b hzb hbo
    change S.length ≤ b at hzb
    rw [hold, contents_length] at hbo
    rw [hold, contents_getD f0 b hbo]
    have hI : I = [] := by
      obtain ⟨j, -, -, hIe⟩ := himg
      rw [hIe, hH]; simp
    have hSe : S = segStream C Mr d lay.cuts lay.cuts.length := by
      rw [hS, hI, ← hH]
    have hf0c := hfc g0 hg0
    rw [hf0] at hf0c
    exact crash_tail_zeros habs hg0 hZ hf0c b (by rw [← hSe]; exact hzb) hbo
  case torn =>
    -- a synced history: the image is the history, the stream the old one, `old` kept past it
    intro hm ht hth hx
    have hI : I = d.H := by
      obtain ⟨j, h1, h2, hIe⟩ := himg
      rw [hIe]; exact List.take_of_length_le (by omega)
    refine ⟨hI, ?_⟩
    have hfc := hx g0 hg0
    rw [hf0] at hfc
    have hSe : S = segStream C Mr d lay.cuts lay.cuts.length := by
      rw [hS, hI]
    have e : WalEnc.chainEnd C 0#32 (recsOfSegs C Mr d'.metadata (segsOf (histM d') lay.cuts)) =
        WalEnc.chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)) := by
      simp [d', histM, hI]
    refine ⟨rfl, ?_⟩
    show TornAt C (crashLay fo lay q S.length (crashTgtR C Mr d lay I) (crashPre C Mr d lay)).old S.length
      (WalEnc.chainEnd C 0#32 (recsOfSegs C Mr d'.metadata (segsOf (histM d') lay.cuts)))
    rw [hold, e, hSe, ← ht.1]
    exact crash_tail_tornH habs hg0 hfc ht.1 (hth g0 hg0)

/-! ## All the WALs -/

theorem mem_segsAll_all {Ls : GMap GoString WalLay} {dir : GoString} {lay : WalLay}
    (h : Ls !! dir = some lay) {g : SegG} (hg : g ∈ lay.pg ++ lay.segs) : g ∈ segsAll Ls := by
  unfold segsAll
  exact List.mem_flatMap.2 ⟨(dir, lay), (GMap.mem_toList Ls dir lay).2 h, hg⟩

theorem mem_segsAll {Ls : GMap GoString WalLay} {dir : GoString} {lay : WalLay}
    (h : Ls !! dir = some lay) {g : SegG} (hg : g ∈ lay.segs) : g ∈ segsAll Ls :=
  mem_segsAll_all h (List.mem_append_right _ hg)

theorem mem_segsAll_pg {Ls : GMap GoString WalLay} {dir : GoString} {lay : WalLay}
    (h : Ls !! dir = some lay) {g : SegG} (hg : g ∈ lay.pg) : g ∈ segsAll Ls :=
  mem_segsAll_all h (List.mem_append_left _ hg)

/-- A segment of the layouts is a segment of one of them, named or removed since the directory's
last sync. -/
theorem segsAll_mem {Ls : GMap GoString WalLay} {g : SegG} (h : g ∈ segsAll Ls) :
    ∃ dir lay, Ls !! dir = some lay ∧ g ∈ lay.pg ++ lay.segs := by
  unfold segsAll at h
  obtain ⟨⟨dir, lay⟩, hkv, hg⟩ := List.mem_flatMap.1 h
  exact ⟨dir, lay, (GMap.mem_toList Ls dir lay).1 hkv, hg⟩

/-- With nothing removed from any layout, a segment of the layouts is a named one of one of them. -/
theorem segsAll_mem_nil {Ls : GMap GoString WalLay}
    (hpg : ∀ dir lay, Ls !! dir = some lay → lay.pg = []) {g : SegG} (h : g ∈ segsAll Ls) :
    ∃ dir lay, Ls !! dir = some lay ∧ g ∈ lay.segs := by
  obtain ⟨dir, lay, hl, hg⟩ := segsAll_mem h
  rw [hpg dir lay hl, List.nil_append] at hg
  exact ⟨dir, lay, hl, hg⟩

theorem pairwise_mem_ne {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by cases ha
  | c :: l, hl, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 ha with ea | ha'
    · rcases List.mem_cons.1 hb with eb | hb'
      · exact absurd (ea.trans eb.symm) hne
      · rw [ea]; exact hl.1 b hb'
    · rcases List.mem_cons.1 hb with eb | hb'
      · rw [eb]; exact hs _ _ (hl.1 a ha')
      · exact pairwise_mem_ne hs hl.2 ha' hb' hne

/-- **The segments' inodes are distinct** iff they are within each layout and across layouts. -/
theorem segsAll_nodup_iff (Ls : GMap GoString WalLay) :
    ((segsAll Ls).map (·.ino)).Nodup ↔
      (∀ dir lay, Ls !! dir = some lay → ((lay.pg ++ lay.segs).map (·.ino)).Nodup) ∧
      (∀ dir dir' lay lay', dir ≠ dir' → Ls !! dir = some lay → Ls !! dir' = some lay' →
        ∀ g ∈ lay.pg ++ lay.segs, ∀ g' ∈ lay'.pg ++ lay'.segs, g.ino ≠ g'.ino) := by
  unfold segsAll
  rw [List.map_flatMap]
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  have hk := GMap.toList_keys_nodup Ls
  unfold List.Nodup at hk
  rw [List.pairwise_map] at hk
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun dir lay h => h1 (dir, lay) ((GMap.mem_toList _ _ _).2 h),
      fun dir dir' lay lay' hne hl hl' g hg g' hg' => ?_⟩
    have := pairwise_mem_ne (R := fun a₁ a₂ : GoString × WalLay =>
        ∀ x ∈ (a₁.2.pg ++ a₁.2.segs).map (·.ino), ∀ y ∈ (a₂.2.pg ++ a₂.2.segs).map (·.ino), x ≠ y)
      (fun a b h x hx y hy => (h y hy x hx).symm) h2 ((GMap.mem_toList _ _ _).2 hl)
      ((GMap.mem_toList _ _ _).2 hl') (fun h => hne (congrArg Prod.fst h))
    exact this _ (List.mem_map_of_mem hg) _ (List.mem_map_of_mem hg')
  · rintro ⟨h1, h2⟩
    refine ⟨fun kv hkv => h1 kv.1 kv.2 ((GMap.mem_toList _ _ _).1 hkv), ?_⟩
    refine hk.imp_of_mem (fun {a b} ha hb hab => ?_)
    intro x hx y hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hy
    exact h2 a.1 b.1 a.2 b.2 hab ((GMap.mem_toList _ _ _).1 ha) ((GMap.mem_toList _ _ _).1 hb)
      g hg g' hg'

/-- The named segments' inodes of a layout are distinct. -/
theorem segsAll_nodup_segs {Ls : GMap GoString WalLay} (h : ((segsAll Ls).map (·.ino)).Nodup)
    {dir : GoString} {lay : WalLay} (hl : Ls !! dir = some lay) : (lay.segs.map (·.ino)).Nodup := by
  have := ((segsAll_nodup_iff Ls).1 h).1 dir lay hl
  rw [List.map_append] at this
  exact (List.nodup_append.1 this).2.1

/-- The segments' inodes of two layouts differ. -/
theorem segsAll_nodup_ne {Ls : GMap GoString WalLay} (h : ((segsAll Ls).map (·.ino)).Nodup)
    {dir dir' : GoString} {lay lay' : WalLay} (hne : dir ≠ dir') (hl : Ls !! dir = some lay)
    (hl' : Ls !! dir' = some lay') {g g' : SegG} (hg : g ∈ lay.segs) (hg' : g' ∈ lay'.segs) :
    g.ino ≠ g'.ino :=
  ((segsAll_nodup_iff Ls).1 h).2 dir dir' lay lay' hne hl hl' g (List.mem_append_right _ hg) g'
    (List.mem_append_right _ hg')

/-- A layout's segments keep their removed ones in front. -/
theorem sub_pg {lay lay' : WalLay} (hpg : lay'.pg = lay.pg)
    (h : (lay'.segs.map (·.ino)).Sublist (lay.segs.map (·.ino))) :
    ((lay'.pg ++ lay'.segs).map (·.ino)).Sublist ((lay.pg ++ lay.segs).map (·.ino)) := by
  rw [List.map_append, List.map_append, hpg]
  exact h.append_left _

/-- Layouts whose segments' inodes are each a sublist of an old layout's (at the same directory)
keep the old layouts' inodes distinct. -/
theorem segsAll_nodup_sub {Ls Ls' : GMap GoString WalLay} (h : ((segsAll Ls).map (·.ino)).Nodup)
    (hsub : ∀ dir lay', Ls' !! dir = some lay' → ∃ lay, Ls !! dir = some lay ∧
      ((lay'.pg ++ lay'.segs).map (·.ino)).Sublist ((lay.pg ++ lay.segs).map (·.ino))) :
    ((segsAll Ls').map (·.ino)).Nodup := by
  obtain ⟨h1, h2⟩ := (segsAll_nodup_iff Ls).1 h
  refine (segsAll_nodup_iff Ls').2 ⟨fun dir lay' hl' => ?_, fun dir dir' l1 l2 hne h1' h2' g hg g' hg' => ?_⟩
  · obtain ⟨lay, hl, hs⟩ := hsub dir lay' hl'
    exact (h1 dir lay hl).sublist hs
  · obtain ⟨k1, hk1, hs1⟩ := hsub dir l1 h1'
    obtain ⟨k2, hk2, hs2⟩ := hsub dir' l2 h2'
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 (hs1.subset (List.mem_map_of_mem (f := (·.ino)) hg))
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 (hs2.subset (List.mem_map_of_mem (f := (·.ino)) hg'))
    rw [← ex, ← ey]
    exact h2 dir dir' k1 k2 hne hk1 hk2 x hx y hy

theorem inArea_name {r dir nm nm' : GoString} (h : InArea r dir nm) (h' : InArea r dir nm') :
    nm = nm' := by
  have e := h.2.symm.trans h'.2
  exact List.append_cancel_left e

/-- What the crash leaves of the WAL in `dir` (`d` its state): its crashed state and next layout. -/
def CrashGood (C : WalCodec) (Mr : WalMarshal) (jr : Ino) (s : AbsDiskState)
    (Ls : GMap GoString WalLay) (m' : Tree) (st' : Fs.OsState) (c : Option GoString) (dir : GoString) (d : WalDur)
    (o : Option (WalDur × WalLay)) : Prop :=
  (walCrash d (o.map Prod.fst) ∧ ∀ d', o.map Prod.fst = some d' → walImgS d.H d.m d'.H) ∧
  (o = none → ∃ nm, InArea s.area dir nm ∧ m'.entry jr nm = none) ∧
  (∀ d' lay', o = some (d', lay') → ∃ nm, InArea s.area dir nm ∧
    lay'.jr = jr ∧ lay'.nm = nm ∧ m'.entry jr nm = some (.dir lay'.j) ∧
    WalAbsD C Mr d' lay' (entsOf m' lay'.j) ∧
    RecsFit C (recsOfSegs C Mr d'.metadata (segsOf (histM d') lay'.cuts)) ∧
    lay'.wr = lay'.so ∧ lay'.wr = lay'.z0 ∧
    lay'.z0 = (segStream C Mr d' lay'.cuts lay'.cuts.length).length ∧
    (∀ g, lay'.segs.getLast? = some g → g.bs = lay'.old.map durB ∧ SegExact g) ∧
    (∃ lay, Ls !! dir = some lay ∧
      (lay'.segs.map (·.ino)).Sublist ((lay.pg ++ lay.segs).map (·.ino))) ∧
    (∀ g ∈ lay'.segs, g.ino ∈ (segsAll Ls).map (·.ino) ∧
      ∃ f, st'.fs.files !! g.ino = some f ∧ g.om = initMeta f ∧ g.bs = f.contents.map durB) ∧
    ∀ lay, Ls !! dir = some lay → lay'.j = lay.j ∧ lay'.pg = [] ∧
      ∀ g ∈ lay'.segs, ∃ g1 ∈ lay.pg ++ lay.segs, g1.name = g.name ∧ g1.ino = g.ino) ∧
  (∀ d' lay', o = some (d', lay') → ∀ lay, Ls !! dir = some lay → d.H = [] → TailZeros lay →
    TailZeros lay') ∧
  (∀ d' lay', o = some (d', lay') → ∀ lay, Ls !! dir = some lay → lay'.pre = lay.pre ∨ lay'.pre = d.H) ∧
  (∀ d' lay', o = some (d', lay') → ∀ lay, Ls !! dir = some lay → c ≠ some dir → d.m = d.H.length →
    TailTorn C Mr d lay → TornHandle C Mr d lay → d'.H = d.H ∧ TailTorn C Mr d' lay')

theorem crashGood_exists (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino)
    (s : AbsDiskState) (Ls : GMap GoString WalLay) (cl : List Claim) (n : Nat) (m' : Tree)
    (st st' : Fs.OsState) (hok : WalsOk C Mr R jr s Ls cl n)
    (hreg : RegionCrashed cl n m') (htree : st'.fs.treeDur = m') (hw1 : W1 C st st')
    (hfiles : ∀ g ∈ segsAll Ls,
      FileCrashedR g.om [(0, DFrac.own (1 : Qp).half, g.bs)] (st'.fs.files !! g.ino) ∧
      (Named m' g.ino → (st'.fs.files !! g.ino).isSome) ∧
      ∃ f, st.fs.files !! g.ino = some f ∧ (∀ b (y : ByteG), g.bs[b]? = some y → f.cand b = y.2) ∧
        ∀ b c, g.om.size ≤ b → g.om.pc b = some c → f.cand b = c)
    (c : Option GoString)
    (hdk : ∀ dir d lay, s.wal !! dir = some d → Ls !! dir = some lay → c ≠ some dir →
      CrashOkA C Mr (walFullD d lay.pg lay) (unpurge lay.pg lay) none cl n)
    (dir : GoString) (d : WalDur) (hd : s.wal !! dir = some d) :
    ∃ o, CrashGood C Mr jr s Ls m' st' c dir d o := by
  obtain ⟨lay, nm, hj, hLs, hin, hjr, hnm, -, habsL, ⟨ents0, habs⟩, ⟨alt, halt, hcok⟩, -⟩ := hok.1 dir d hd
  -- the crash condition is the full layout's (the segments removed since the last directory sync back)
  have hf : ∀ g ∈ (unpurge lay.pg lay).segs, _ := fun g hg => hfiles g (mem_segsAll_all hLs hg)
  have hw1G := w1G_of_W1 C st st' m' (unpurge lay.pg lay) hw1 htree
    (fun g hg => by
      obtain ⟨-, -, f, hf1, hc, hpc⟩ := hf g hg
      exact ⟨f, hf1, segBytesX_cand (habs.metas g hg).1 hc hpc⟩)
  have hct := hcok m' (fun i => st'.fs.files !! i) hreg (fun g hg => (hf g hg).1)
    (fun g hg hin => (hf g hg).2.1 (named_of_mem_walInos hin)) hw1G
  -- with no cut pending on `dir`, no alternative (`DirKeysOk`): the full layout's `CrashTo`
  have hctN : c ≠ some dir →
      CrashTo C Mr (walFullD d lay.pg lay) (unpurge lay.pg lay) m' (fun i => st'.fs.files !! i) := fun hc => by
    rcases hdk dir d lay hd hLs hc m' (fun i => st'.fs.files !! i) hreg (fun g hg => (hf g hg).1)
      (fun g hg hin => (hf g hg).2.1 (named_of_mem_walInos hin)) hw1G with h | ⟨_, h, -⟩
    · exact h
    · cases h
  -- the layout whose `CrashTo` the crash gives: the full one, or the one before a pending cut's rename
  -- (with an empty history, the full one: there is one segment, no strict prefix to fall back to)
  obtain ⟨lay0, ents0, habs0, hjr0, hnm0, hj0, hpre, hct0, htz0, hpr0, hfull⟩ : ∃ lay0 ents0,
      WalAbsD C Mr (walFullD d lay.pg lay) lay0 ents0 ∧
      lay0.jr = lay.jr ∧ lay0.nm = lay.nm ∧ lay0.j = lay.j ∧ lay0.segs <+: (unpurge lay.pg lay).segs ∧
      CrashTo C Mr (walFullD d lay.pg lay) lay0 m' (fun i => st'.fs.files !! i) ∧
      (d.H = [] → TailZeros lay → TailZeros lay0) ∧ lay0.pre = lay.pre ∧
      (c ≠ some dir → lay0 = unpurge lay.pg lay) := by
    by_cases hc : c ≠ some dir
    · exact ⟨unpurge lay.pg lay, _, habs, rfl, rfl, rfl, List.prefix_refl _, hctN hc, fun _ hZ => hZ, rfl,
        fun _ => rfl⟩
    rcases hct with h | ⟨l0, hl0, h⟩
    · exact ⟨unpurge lay.pg lay, _, habs, rfl, rfl, rfl, List.prefix_refl _, h, fun _ hZ => hZ, rfl,
        fun _ => rfl⟩
    · obtain ⟨⟨e0, ha0⟩, h1, h2, hj', h3⟩ := halt l0 hl0
      refine ⟨l0, e0, ha0, h1, h2, hj', h3.1, h, fun hH _ => absurd h3.2.1 ?_, h3.2.2, fun h' => absurd h' hc⟩
      have := (ha0.segs_of_nil hH).2.1
      have := (habs.segs_of_nil hH).2.1
      omega
  rcases crashTo_start C Mr (walFullD d lay.pg lay) lay0 _ m' (fun i => st'.fs.files !! i) habs0
    (fun g hg => (hf g (hpre.subset hg)).2.1) hct0 with ⟨hn, he⟩ | ⟨d', lay', hc, hjr', hnm', he, hrest⟩
  · refine ⟨none, ⟨Or.inl ⟨hn, rfl⟩, fun _ h => by cases h⟩, fun _ => ⟨nm, hin, ?_⟩,
      fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h)⟩
    rw [← hjr, ← hnm, ← hjr0, ← hnm0]; exact he
  · refine ⟨some (d', { lay' with pg := [] }), ⟨hc.1, fun d1 h1 => by cases h1; exact hc.2⟩,
      fun h => (by cases h), fun d1 l1 h => ?_, fun d1 l1 h lay1 hl1 hH hZ => ?tz,
      fun d1 l1 h lay1 hl1 => ?pre, fun d1 l1 h lay1 hl1 hc hm ht hth => ?torn⟩
    case torn =>
      -- (T3 non-return) no cut pending: the full layout crashed (`crashTo_start`'s torn conjunct)
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hLs] at hl1; cases hl1
      have e := hfull hc
      subst e
      have hlast : (unpurge lay.pg lay).segs.getLast? = lay.segs.getLast? := by
        simp only [unpurge_segs]; rw [List.getLast?_append]
        cases e : lay.segs.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 e) habsL.nonempty
        | some g => rfl
      obtain ⟨hH', ht'⟩ := hrest.2.2.2.2.2.2.2.2.2.2.2.2 hm
        ((TailTorn.congr (d' := walFullD d lay.pg lay) rfl rfl ht).congr_lay rfl rfl rfl)
        (TornHandle.congr_lay (lay := lay) (lay' := unpurge lay.pg lay) rfl rfl hlast
          (TornHandle.congr (d' := walFullD d lay.pg lay) rfl rfl hth))
        (fun g hg => (hf g (List.mem_of_getLast? hg)).1)
      exact ⟨hH', ht'.congr_lay rfl rfl rfl⟩
    case tz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hLs] at hl1; cases hl1
      exact hrest.2.2.2.2.2.2.2.2.2.2.2.1 hH (htz0 hH hZ)
        (fun g hg => (hf g (hpre.subset (List.mem_of_getLast? hg))).1)
    case pre =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hLs] at hl1; cases hl1
      show lay'.pre = lay.pre ∨ lay'.pre = d.H
      rw [hrest.2.2.2.2.2.2.2.2.2.2.1]
      unfold crashPre
      split
      · exact Or.inl hpr0
      · exact Or.inr rfl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ha, hfit, h1, h2, h3, h4, hsub, h5, hj6, h6, -, -, -⟩ := hrest
    refine ⟨nm, hin, by rw [← hjr, ← hjr0, ← hjr'], by rw [← hnm, ← hnm0, ← hnm'],
      by rw [← hjr, ← hnm, ← hjr0, ← hnm0]; exact he, ha.setPg [], hfit,
      h1, h2, h3, h4, ⟨lay, hLs, hsub.trans (hpre.sublist.map _)⟩, fun g hg => ?_, fun lay1 hl1 => ?_⟩
    rotate_left
    · rw [hLs] at hl1; cases hl1
      refine ⟨by rw [← hj0, ← hj6], rfl, fun g hg => ?_⟩
      obtain ⟨g1, hg1, e1, e2⟩ := h6 g hg
      exact ⟨g1, hpre.subset hg1, e1, e2⟩
    obtain ⟨hi, hrest⟩ := h5 g hg
    refine ⟨?_, hrest⟩
    obtain ⟨g1, hg1, he1⟩ := List.mem_map.1 hi
    rw [← he1]
    exact List.mem_map_of_mem (f := (·.ino)) (mem_segsAll_all hLs (hpre.subset hg1))

/-- A map with the keys of `m`, each value given by `f`. -/
def gmapBind {K V V' : Type} [DecidableEq K] (m : GMap K V) (f : K → V → Option V') : GMap K V' :=
  ⟨fun k => (m !! k).bind (f k), by
    obtain ⟨l, hl⟩ := m.finite
    refine ⟨l, fun k h => hl k ?_⟩
    cases hm : m.lookup k with
    | none =>
      exfalso
      have : (m !! k) = none := hm
      simp [this] at h
    | some v => rfl⟩

theorem gmapBind_lookup {K V V' : Type} [DecidableEq K] (m : GMap K V) (f : K → V → Option V')
    (k : K) : gmapBind m f !! k = (m !! k).bind (f k) := rfl

/-- **What a generation's start says of the WALs** (pure), the tree being `m` (nothing logged):
each WAL of `s` has a layout whose directory is at its name in the area, with the static relation
over the directory's entries, every segment's bytes durable and nothing appended; a WAL name of
the area with no WAL is absent (`AbsentNone`); every durable directory resolves. -/
def WalsStart (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (s : AbsDiskState)
    (Ls : GMap GoString WalLay) (m : Tree) : Prop :=
  (∀ dir d, s.wal !! dir = some d → ∃ lay nm, Ls !! dir = some lay ∧ InArea s.area dir nm ∧
    lay.jr = jr ∧ lay.nm = nm ∧ m.entry jr nm = some (.dir lay.j) ∧
    WalAbsD C Mr d lay (entsOf m lay.j) ∧
    RecsFit C (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)) ∧
    lay.wr = lay.so ∧ lay.wr = lay.z0 ∧ lay.z0 = (segStream C Mr d lay.cuts lay.cuts.length).length ∧
    (∀ g, lay.segs.getLast? = some g → g.bs = lay.old.map durB ∧ SegExact g)) ∧
  (∀ dir, s.wal !! dir = none → Ls !! dir = none) ∧
  (∀ dir nm, InArea s.area dir nm → s.wal !! dir = none → m.entry jr nm = none) ∧
  (∀ dd, s.dirs !! dd = some () → ∃ J, lookupH R (m, []) dd = some (.dir J)) ∧
  (∀ dir lay, Ls !! dir = some lay → SegsNamed lay.segs (entsOf m lay.j)) ∧
  (∀ dir lay, Ls !! dir = some lay → lay.j ≠ jr ∧ lay.pg = [] ∧ SegsZf lay.segs)

/-- **The crash's pure core** (plan §2.2): from what the invariant says of the WALs, what a crash of
the claims allows of the tree (`m'`), what the crash did to each segment (`FileCrashedR` of its
halves, its candidates the state's) and W1: the crashed WAL state `s'` (`walStCrash s s'`) and its
layouts over `m'` and the crashed files (a WAL-less name absent, as `AbsentNone` or `CrashTo`'s left
disjunct leaves it). Each WAL's crash condition gives its `CrashTo` (W1 over the
ghost candidates, `W1G`, from W1 over the state's: `w1G_of_W1`, the only place W1 enters); the new
layout keeps the cuts, the kept segments with their files' start resources, the last file's image
as the bytes under its stream (`crashTo_start`).

**What it rests on** (etcd_safe P6, 2026-11-25): the world premise W1 (`W1.lean`, `hw1`) and nothing
else of the world. In the states the WAL reaches every frame is written over zeros (below), so a crash W1
excludes is a CRC-32C collision on the `Data` of a frame whose bytes under it were zero; a torn `Type`
over zeros reads as type 0, an error. Tears over stale bytes are out of scope
(`nonissues/etcd-wal-record-type-outside-crc.md`). **No frame over stale bytes**, with the torn-Save fix
(fork `e94f33b50`): a `Save` (entry records, then its state record) and a cut's headers only append at
the tail's write offset, and every byte from there on is zero and synced before the first append: a new
segment is `alloc`'s `N.tmp`, opened with `O_TRUNC` and preallocated (zeros); `Create`'s first segment
is a new file in its emptied temporary directory, preallocated; an opened WAL's write-mode `ReadAll` zeroes from its end, which is `pendOff` (before the
dropped entry run of an interrupted `Save`) when there is one, and `Fdatasync`s the zeroing before
returning (`wal.go`'s `ReadAll`, `ZeroToEnd`). So the next `Save` writes over the zeroed run, never
over its stale frames. -/
theorem walCrash_pure (C : WalCodec) (_hC : C.Ok) (Mr : WalMarshal) (R : Roots) (jr : Ino)
    (s : AbsDiskState) (Ls : GMap GoString WalLay) (cl : List Claim) (n : Nat) (m' : Tree)
    (st st' : Fs.OsState) (hok : WalsOk C Mr R jr s Ls cl n) (han : AbsentNone s jr cl n)
    (hnm : WalsNamed Ls cl n) (hk : walKeysInArea s)
    (hjne : ∀ dir lay, Ls !! dir = some lay → lay.j ≠ jr)
    (hreg : RegionCrashed cl n m') (htree : st'.fs.treeDur = m') (hw1 : W1 C st st')
    (hfiles : ∀ g ∈ segsAll Ls,
      FileCrashedR g.om [(0, DFrac.own (1 : Qp).half, g.bs)] (st'.fs.files !! g.ino) ∧
      (Named m' g.ino → (st'.fs.files !! g.ino).isSome) ∧
      ∃ f, st.fs.files !! g.ino = some f ∧ (∀ b (y : ByteG), g.bs[b]? = some y → f.cand b = y.2) ∧
        ∀ b c, g.om.size ≤ b → g.om.pc b = some c → f.cand b = c)
    (c : Option GoString)
    (hdk : ∀ dir d lay, s.wal !! dir = some d → Ls !! dir = some lay → c ≠ some dir →
      CrashOkA C Mr (walFullD d lay.pg lay) (unpurge lay.pg lay) none cl n) :
    ∃ (s' : AbsDiskState) (Ls' : GMap GoString WalLay), walStCrashS s s' ∧ s'.area = s.area ∧
      walKeysInArea s' ∧ WalsStart C Mr R jr s' Ls' m' ∧ ((segsAll Ls').map (·.ino)).Nodup ∧
      (∀ dir lay, Ls' !! dir = some lay → ∀ g ∈ lay.segs, g.ino ∈ (segsAll Ls).map (·.ino) ∧
        ∃ f, st'.fs.files !! g.ino = some f ∧ g.om = initMeta f ∧ g.bs = f.contents.map durB) ∧
      (∀ dir lay', Ls' !! dir = some lay' → ∃ lay, Ls !! dir = some lay ∧ lay'.j = lay.j) ∧
      (∀ dir d lay lay', s.wal !! dir = some d → Ls !! dir = some lay → Ls' !! dir = some lay' →
        d.H = [] → TailZeros lay → TailZeros lay') ∧
      (∀ dir d lay lay', s.wal !! dir = some d → Ls !! dir = some lay → Ls' !! dir = some lay' →
        lay'.pre = lay.pre ∨ lay'.pre = d.H) ∧
      ∀ dir d lay lay', s.wal !! dir = some d → Ls !! dir = some lay → Ls' !! dir = some lay' →
        c ≠ some dir → d.m = d.H.length → TailTorn C Mr d lay → TornHandle C Mr d lay →
        ∃ d', s'.wal !! dir = some d' ∧ d'.H = d.H ∧ TailTorn C Mr d' lay' := by
  classical
  let G := CrashGood C Mr jr s Ls m' st' c
  let F : GoString → WalDur → Option (WalDur × WalLay) := fun dir d =>
    if h : ∃ o, G dir d o then Classical.choose h else none
  have hF : ∀ dir d, s.wal !! dir = some d → G dir d (F dir d) := by
    intro dir d hd
    have h := crashGood_exists C Mr R jr s Ls cl n m' st st' hok hreg htree hw1 hfiles c hdk dir d hd
    show G dir d (if h : ∃ o, G dir d o then Classical.choose h else none)
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  let s' : AbsDiskState := { s with wal := gmapBind s.wal (fun k d => (F k d).map Prod.fst) }
  let Ls' : GMap GoString WalLay := gmapBind s.wal (fun k d => (F k d).map Prod.snd)
  have hs' : ∀ dir, s'.wal !! dir = (s.wal !! dir).bind (fun d => (F dir d).map Prod.fst) :=
    fun dir => gmapBind_lookup _ _ _
  have hLs' : ∀ dir, Ls' !! dir = (s.wal !! dir).bind (fun d => (F dir d).map Prod.snd) :=
    fun dir => gmapBind_lookup _ _ _
  -- the new WALs, from their old ones
  have hsome : ∀ dir d', s'.wal !! dir = some d' → ∃ d lay, s.wal !! dir = some d ∧
      F dir d = some (d', lay) := by
    intro dir d' h
    rw [hs'] at h
    cases hd : s.wal !! dir with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      cases hFd : F dir d with
      | none => rw [hFd] at h; cases h
      | some p =>
        rw [hFd] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨d, p.2, rfl, by rw [hFd, ← h]⟩
  have hsomeL : ∀ dir lay, Ls' !! dir = some lay → ∃ d d', s.wal !! dir = some d ∧
      F dir d = some (d', lay) := by
    intro dir lay h
    rw [hLs'] at h
    cases hd : s.wal !! dir with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      cases hFd : F dir d with
      | none => rw [hFd] at h; cases h
      | some p =>
        rw [hFd] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨d, p.1, rfl, by rw [hFd, ← h]⟩
  refine ⟨s', Ls', ⟨⟨rfl, rfl, fun dir d hd => ?_, fun dir hd => ?_⟩, fun dir d d' hd hd' => ?_⟩, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun dir lay' h => ?_, ?tzc, ?prec, ?tornc⟩
  case tzc =>
    -- F-Z across the crash, for a WAL with an empty history
    intro dir d lay lay' hd hLs hLs' hH hZ
    obtain ⟨d0, d', hd0, hFd⟩ := hsomeL dir lay' hLs'
    rw [hd] at hd0; cases hd0
    exact (hF dir d hd).2.2.2.1 d' lay' hFd lay hLs hH hZ
  case prec =>
    -- (TORN step 6) the next generation's pre-crash history: the layout's, or the history
    intro dir d lay lay' hd hLs hLs'
    obtain ⟨d0, d', hd0, hFd⟩ := hsomeL dir lay' hLs'
    rw [hd] at hd0; cases hd0
    exact (hF dir d hd).2.2.2.2.1 d' lay' hFd lay hLs
  case tornc =>
    -- (T3 non-return) a synced torn WAL with no cut pending: its crashed state and boot layout torn
    intro dir d lay lay' hd hLs hLs' hc hm ht hth
    obtain ⟨d0, d', hd0, hFd⟩ := hsomeL dir lay' hLs'
    rw [hd] at hd0; cases hd0
    obtain ⟨hH, ht'⟩ := (hF dir d hd).2.2.2.2.2 d' lay' hFd lay hLs hc hm ht hth
    exact ⟨d', by rw [hs', hd]; simp [hFd], hH, ht'⟩
  rotate_right
  · -- each new layout's directory is an old layout's
    obtain ⟨d, d', hd, hFd⟩ := hsomeL dir lay' h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hn⟩ := (hF dir d hd).2.2.1 d' lay' hFd
    obtain ⟨lay, -, -, hLs, -⟩ := hok.1 dir d hd
    exact ⟨lay, hLs, (hn lay hLs).1⟩
  · rw [hs', hd]; exact (hF dir d hd).1.1
  · rw [hs', hd]; rfl
  · rw [hs', hd] at hd'; exact (hF dir d hd).1.2 d' hd'
  · intro k d' h
    obtain ⟨d, -, hd, -⟩ := hsome k d' h
    exact hk k d hd
  · intro dir d' h
    obtain ⟨d, lay, hd, hFd⟩ := hsome dir d' h
    obtain ⟨nm, hin, hjr, hnm, he, ha, hfit, h1, h2, h3, h4, -, -, -⟩ := (hF dir d hd).2.2.1 d' lay hFd
    refine ⟨lay, nm, ?_, hin, hjr, hnm, he, ha, hfit, h1, h2, h3, h4⟩
    rw [hLs', hd]; simp [hFd]
  · intro dir h
    rw [hLs']
    rw [hs'] at h
    cases hd : s.wal !! dir with
    | none => rfl
    | some d =>
      rw [hd] at h
      simp only [Option.bind_some] at h ⊢
      cases hFd : F dir d with
      | none => rfl
      | some p => rw [hFd] at h; cases h
  · intro dir nm hin h
    rw [hs'] at h
    cases hd : s.wal !! dir with
    | none => exact (han dir nm hin hd).2 m' hreg
    | some d =>
      rw [hd] at h
      simp only [Option.bind_some] at h
      cases hFd : F dir d with
      | none =>
        obtain ⟨nm', hin', he⟩ := (hF dir d hd).2.1 hFd
        rw [inArea_name hin hin', he]
      | some p => rw [hFd] at h; cases h
  · intro dd hdd
    exact hok.2.2.2.2.2 dd hdd m' hreg
  · -- the kept segments are at their names (`WalsNamed`'s crash clause)
    intro dir lay' h
    obtain ⟨d, d', hd, hFd⟩ := hsomeL dir lay' h
    obtain ⟨-, -, -, -, -, ha, -, -, -, -, -, -, -, hn⟩ := (hF dir d hd).2.2.1 d' lay' hFd
    obtain ⟨lay, -, -, hLs, -⟩ := hok.1 dir d hd
    obtain ⟨hj, -, hg⟩ := hn lay hLs
    obtain ⟨hC1, hC2, -⟩ := (hnm dir lay hLs).2.1 m' hreg
    rw [hj]
    refine ⟨fun g hg' => ?_, hC2⟩
    obtain ⟨g1, hg1, e1, e2⟩ := hg g hg'
    have hin : g.ino ∈ walInos (entsOf m' lay.j) := by
      rw [← hj, ha.names.1]; exact List.mem_map_of_mem (f := (·.ino)) hg'
    obtain ⟨hw, hent⟩ := hC1 g1 hg1
    rw [← e1, ← e2]
    exact ⟨hw, hent (by rw [e2]; exact hin)⟩
  · -- no WAL's directory is the area's (the crash keeps each layout's directory)
    intro dir lay' h
    obtain ⟨d, d', hd, hFd⟩ := hsomeL dir lay' h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hi, hn⟩ := (hF dir d hd).2.2.1 d' lay' hFd
    obtain ⟨lay, -, -, hLs, -⟩ := hok.1 dir d hd
    rw [(hn lay hLs).1]
    refine ⟨hjne dir lay hLs, (hn lay hLs).2.1, fun g hg z hz => ?_⟩
    -- the crash's segments are their files' images (`initMeta`): zeros known from the last page's end
    obtain ⟨-, f, -, hom, -⟩ := hi g hg
    rw [hom] at hz ⊢
    simp only [initMeta, Option.some.injEq] at hz ⊢
    subst hz
    exact le_pageEnd _
  · refine segsAll_nodup_sub hok.2.2.1 (fun dir lay h => ?_)
    obtain ⟨d, d', hd, hFd⟩ := hsomeL dir lay h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h5, -, hn⟩ := (hF dir d hd).2.2.1 d' lay hFd
    obtain ⟨lay1, hl1, hs1⟩ := h5
    exact ⟨lay1, hl1, by rw [(hn lay1 hl1).2.1, List.nil_append]; exact hs1⟩
  · intro dir lay h
    obtain ⟨d, d', hd, hFd⟩ := hsomeL dir lay h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h5, -⟩ := (hF dir d hd).2.2.1 d' lay hFd
    exact h5

/-! ### The synced mark at a generation's start (B4-R gap 3(b), 2026-12-05, #50 7435332658)

A crash keeps each WAL's abstract synced mark (`walCrash`: `m` unchanged), but at the new generation's start
every byte of the WAL's files is durable (`WalsStart`: `so = z0 =` the stream's end). The new generation's
state therefore starts with every mark raised to its history's length (`raiseM`): `WalsStart` holds there
too (`walsStart_raise`), and the start's crash condition (`walAbs_crashOk_start`) already keeps the whole
history. The program's view of a WAL is a lower bound of its state (`walDurLe`: `m` below), so the views a
crash gives keep their statements.

Why the raise is sound (etcd-grove-03's check, #50 7435433612): the raised state is only the WAL layer's
own ghost state. `walGhost_init` allocates both halves of the new generation's map (`W'.hA`) at the state
it is given, not at the AbsDisk extension's state interpretation, and the trusted crash relation
(`walStCrashS s s'`) stays at the unraised `s'`. The only tie from that state to the disk is `WalsStart`'s
`WalAbsD`, which reads `m` only as bounds (`synced`, `lastSynced`): at the start `so` is the stream's end, so
`walAbsD_raise` is the whole argument. Nothing else the crash states reads `m` (`raiseM_area`, `_dirs`,
`walKeysInArea_raise`, `walsBounded_raise`, `walsStepped_raise`). -/

/-- **Every WAL's synced mark raised to its history's length** (`max`: never lowered). -/
def raiseM (s : AbsDiskState) : AbsDiskState :=
  { s with wal := gmapBind s.wal (fun _ d => some { d with m := max d.m d.H.length }) }

theorem raiseM_lookup (s : AbsDiskState) (dir : GoString) :
    (raiseM s).wal !! dir = (s.wal !! dir).map (fun d => { d with m := max d.m d.H.length }) := by
  unfold raiseM
  rw [gmapBind_lookup]
  cases s.wal !! dir <;> rfl

/-- **The static relation at the raised mark**, the start's layout durable (`so` the stream's end). -/
theorem walAbsD_raise {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (h : WalAbsD C Mr d lay ents)
    (hso : lay.so = (segStream C Mr d lay.cuts lay.cuts.length).length) :
    WalAbsD C Mr { d with m := max d.m d.H.length } lay ents := by
  rw [Nat.max_eq_right h.synced.1]
  refine ⟨h.names, h.cuts, h.nameBound, h.cut, h.metas, h.intact, h.last, ⟨Nat.le_refl _, ?_⟩,
    Nat.le_trans h.lastSynced h.synced.1, h.fit, h.tailStop, h.nonempty, h.cutPos, h.seqName, h.tgtPre, h.nameZero⟩
  show (recFrames C ((segRecs C Mr { d with H := d.H.take d.H.length } lay.cuts).getD lay.cuts.length [])).length
    ≤ lay.so
  rw [List.take_length, hso]
  exact Nat.le_refl _

/-- **A generation's start at the raised marks** (`raiseM`). -/
theorem walsStart_raise {C : WalCodec} {Mr : WalMarshal} {R : Roots} {jr : Ino} {s : AbsDiskState}
    {Ls : GMap GoString WalLay} {m : Tree} (h : WalsStart C Mr R jr s Ls m) :
    WalsStart C Mr R jr (raiseM s) Ls m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun dir d' hd' => ?_, fun dir hn => h2 dir ?_, fun dir nm hin hn => h3 dir nm hin ?_, h4, h5, h6⟩
  · rw [raiseM_lookup] at hd'
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hd'
    obtain ⟨lay, nm, hL, hin, hjr, hnm, he, habs, hfit, hw1, hw2, hz, hlast⟩ := h1 dir d hd
    exact ⟨lay, nm, hL, hin, hjr, hnm, he, walAbsD_raise habs (by rw [← hw1, hw2, hz]), hfit, hw1, hw2,
      hz, hlast⟩
  · rw [raiseM_lookup] at hn
    exact Option.map_eq_none_iff.1 hn
  · rw [raiseM_lookup] at hn
    exact Option.map_eq_none_iff.1 hn

theorem raiseM_area (s : AbsDiskState) : (raiseM s).area = s.area := rfl
theorem raiseM_dirs (s : AbsDiskState) : (raiseM s).dirs = s.dirs := rfl

/-- A WAL below its raised self. -/
theorem walDurLe_raise (d : WalDur) : walDurLe d { d with m := max d.m d.H.length } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _, id⟩

theorem walKeysInArea_raise {s : AbsDiskState} (h : walKeysInArea s) : walKeysInArea (raiseM s) := by
  intro k d' hd'
  rw [raiseM_lookup] at hd'
  obtain ⟨d, hd, -⟩ := Option.map_eq_some_iff.1 hd'
  exact h k d hd

theorem walsBounded_raise {s : AbsDiskState} (h : WalsBounded s) : WalsBounded (raiseM s) := by
  intro dir d' hd'
  rw [raiseM_lookup] at hd'
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hd'
  exact h dir d hd

theorem walsStepped_raise {s : AbsDiskState} {n : Nat} (h : WalsStepped s n) : WalsStepped (raiseM s) n := by
  intro dir d' hd'
  rw [raiseM_lookup] at hd'
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hd'
  exact h dir d hd

end crashpure

end WalFs
end EtcdGrove
end Perennial

end
