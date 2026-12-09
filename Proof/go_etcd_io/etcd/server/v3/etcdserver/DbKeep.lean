/-
(B4 S13, 2026-12-04; `notes/etcd-crash-b4.md` §13; BB-1's route (c), `/shared/tmp/coord-03/bb1-open-crash.md`)
**The `db` row of a first start's keep slot before the backend's move** (`e = false`): the state of the file
`member/snap/db` in the crash-aware form minibolt uses (`Proof/os/CrashSt.lean`'s `CState`, the invariant's part
`invResS`), every crash candidate of it what a first start's `Open` leaves (`dbLeft`'s shapes), and the state's
inode the file every crash of the snapshot directory's claim names `db`. Keyed by the claim `(js, hs)` (the slot's
`dataKeepF` holds half of it), not by a path: `csInv`'s `FileAt` needs the file's directory a root, and `member/snap`
is not one.

The thread's part (`ghostVar`'s other half and `thrResS`) is in the row too (hNS H7, T4 rev. 4 (G1): always; until
then "or lent out", which no step used): the first start's crash-mode open takes the whole row at its commit.

Defs tier: the definitions, the allocation from `dbLeft` at a settled claim, and the crash law.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftS
public import Proof.os.CrashSt
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FileDur

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF] [L : GooseLocalGS GF]

/-- **A crash candidate `f` of `db`, of a state whose `OsMeta` is `m`, is what a first start leaves** (`dbLeftK`'s
shapes; hNS H7, N4 (d), 2026-12-08: not an interrupted plain `init`'s bytes, `dbLeft`'s first arm, which a crash-mode
first start never leaves): (hF0e S3d) at any `blank`, a partly
initialized file as bbolt's crash record gives it (`fileInitC`), the state's `OsMeta` and `f`'s bytes
`initImgC` (the crash then makes `fileInitC` of `f`, `initImgC_crash`); or a database image, the empty one or
the meta bucket alone, not empty, unless `blank` (hNS H7, N4 (d) rev. 2, proposed: not empty, so that a crash
leaves `dbLeftK`'s settled arm), with its receipt. -/
def dbGoodI (blank : Bool) (m : OsMeta) (f : OsFile) : IProp GF :=
  iprop(⌜bbolt.initImgC m f.contents⌝ ∨
    ∃ D : bbolt.Data, ⌜bbolt.boltImage f.contents D ∧ f.contents.length ≤ bbolt.boltMaxMapSize ∧
      (blank = true ∨ 0 < f.contents.length ∧
        (D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅))⌝ ∗
      bbolt.boltImageRcpt (hG := ⟨G, L⟩) f.contents)

/-- (hNS H7, N3 rev. 5, 2026-12-08; coordinator-E #84 7505383888) **Every entry of the claim `hs` on `js` that writes
`db` is below the commit bound `n`** (so every crash keeping the entries below `n` keeps them all). -/
def dbWritesBelow (js : Ino) (hs : NamesH) (n : Nat) : Prop :=
  ∀ xe ∈ hs.ents, xe.2.1.op.Writes js go!"db" → xe.1 < n

/-- (hNS H7, N3 rev. 5) **Every entry writing `db` at or above `n` is an unlink of `db`** (`os.Remove`'s entry,
`rmFileEnt`: `.remove js db (.file i)`). -/
def dbUnlinksAbove (js : Ino) (hs : NamesH) (n : Nat) : Prop :=
  ∀ xe ∈ hs.ents, xe.2.1.op.Writes js go!"db" → n ≤ xe.1 → ∃ i, xe.2.1.op = .remove js go!"db" (.file i)

/-- (hNS H7, N3 rev. 5; rev. 6, G-S7, coordinator-E #84 7548451827) **The `db` row's durability condition**
(`dataDbRow`'s `dbKeepF` arm, while `e = false`): every write of `db` committed, or the uncommitted ones unlinks (N3's
own, from the unlink to its `Fsync`), at either `blank`: case (C), a blank WAL whose name may not be durable, unlinks at
`blank = false`, and a crash then leaves what the restart's `bootstrap` removes again (ledger "N3 rev. 6 (G-S7)"). -/
def dbDurOk (js : Ino) (hs : NamesH) (n : Nat) : Prop :=
  dbWritesBelow js hs n ∨ dbUnlinksAbove js hs n

/-- **Every crash candidate of the state is `dbGoodI`.** -/
def dbStOk (blank : Bool) : CState → IProp GF
  | none => iprop(True)
  | some (_, x) => iprop(□ ∀ f : OsFile, ⌜FileCrashedR x.vmeta x.vruns (some f)⌝ -∗ dbGoodI (L := L) blank x.vmeta f)

instance dbStOk_persistent (blank : Bool) (s : CState) : Persistent (dbStOk (L := L) blank s) := by
  rcases s with _ | ⟨i, x⟩ <;> unfold dbStOk <;> infer_instance

/-- **The state's file is the one every crash of the claim `hs` on `js` names `db`**, at a crash keeping the claim's
entries below the commit bound `n`. -/
def dbTie (js : Ino) (hs : NamesH) (n : Nat) (s : CState) : Prop :=
  ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) →
    ∀ i, hs.valAfter js K go!"db" = some (.file i) → sIno s = some i

/-- The idle state of a durable file, nothing frozen. -/
def durSt (m : OsMeta) (bs : List w8) : CSt := ⟨m, bs.map durB, 0, 0, .idle⟩

/-- (hNS H7, N4 (d) rev. 2, 2026-12-08, proposed) **The row's state as allocated** (`dbKeepF_alloc`): none, or the
durable file `dbLeftK` gave, idle, with `dbLeftK`'s facts of its `OsMeta` and bytes; what the take
(`dbKeepF_take`) turns back into `dbLeftK`. (hNS H7, T4 rev. 4 (G3, G1), coordinator-E #84 7549709927) At the file's
data `D` (`∅` for no file and for an interrupted `init`), which the data row's state ghost `γdr` records for code (the
first start's open names it: `bootstrapBackend.spec`'s `D0`). -/
def dbIdle (blank : Bool) (D : bbolt.Data) : CState → IProp GF
  | none => iprop(⌜D = ∅⌝)
  | some (_, x) => iprop(∃ (m : OsMeta) (bs : List w8), ⌜x = durSt m bs⌝ ∗ (⌜bbolt.initImgC m bs ∧ D = ∅⌝ ∨
      ⌜m.maps = ∅ ∧ m.size = bs.length ∧ m.lo = bs.length ∧ m.hi = bs.length ∧
        bbolt.boltImage bs D ∧ bs.length ≤ bbolt.boltMaxMapSize⌝ ∗ bbolt.boltImageRcpt (hG := ⟨G, L⟩) bs ∗
        ⌜(0 < bs.length ∧ m.cut = none ∧ (∃ l, m.xs = some l ∧ ∀ x ∈ l, x = bs.length) ∧
          (D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅)) ∨
          blank = true⌝))

/-- **The `db` row** (see the file header) for the snapshot directory `js`'s claim `hs` at the commit bound `n`.
(hNS H7, T4 rev. 4 (G1), coordinator-E #84 7549709927) At the file's data `D` (`dbIdle`), with the thread's part
always in the row. -/
def dbKeepF (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) : IProp GF :=
  iprop(∃ (γk : GName) (s : CState), ghostVar γk (1 : Qp).half s ∗ invResS (L := L) s ∗ dbStOk (L := L) blank s ∗
    ⌜dbTie js hs n s⌝ ∗
    ghostVar γk (1 : Qp).half s ∗ thrResS (L := L) s ∗ ⌜CsWf s⌝ ∗ dbIdle (L := L) blank D s)

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- A crash candidate of a durable file whose size cannot move is the file. -/
theorem durSt_crashed {m : OsMeta} {bs : List w8} {f : OsFile} (hlo : m.lo = bs.length) (hhi : m.hi = bs.length)
    (hc : FileCrashedR (durSt m bs).vmeta (durSt m bs).vruns (some f)) : f.contents = bs := by
  have hsub : RunsSub [(0, DFrac.own (1 : Qp).half, (durSt m bs).bs)] (durSt m bs).vruns := by
    rw [show (durSt m bs).vruns = (durSt m bs).runs by simp [CSt.vruns, durSt]]
    refine (durSt m bs).runsSub_of _ fun r' hr' k hk => ?_
    simp only [List.mem_singleton] at hr'; subst hr'
    refine ⟨by simpa using hk, by simp, ?_⟩
    simp [CSt.taken, durSt]
  have hm : (durSt m bs).vmeta = m := by simp [CSt.vmeta, durSt]
  rw [hm] at hc
  exact _root_.Perennial.fileCrashed_dur hlo hhi (fileCrashedR_sub hsub hc)

/-- **The row at the start of the generation**, from `dbLeftK` (or no `db`) at a settled claim. -/
theorem dbKeepF_alloc (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino) (hs : NamesH) (blank : Bool) (hset : namesSettled js hs) (E : CoPset) :
    ⊢ (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ dbLeftK (hG := ⟨G, L⟩) i blank) -∗
      |={E}=> ∃ D : bbolt.Data, dbKeepF (L := L) js hs 0 blank D := by
  haveI : ∀ bs, Persistent (bbolt.boltImageRcpt (hG := ⟨G, L⟩) bs) :=
    fun bs => bbolt.boltImageRcpt_persistent (hG := ⟨G, L⟩) (sem := sem) bs
  iintro (%hn | ⟨%i, %hi, Hd⟩)
  · imod ghostVar_alloc (GF := GF) (none : CState) with ⟨%γ, Hv⟩
    icases (ghostVar_split_half (A := CState) γ 1 _).1 $$ Hv with ⟨Hv1, Hv2⟩
    imodintro
    iexists ∅
    unfold dbKeepF
    iexists γ, none
    iframe Hv1
    isplitr
    · unfold invResS; iempintro
    isplitr
    · unfold dbStOk; ipureintro; trivial
    isplitr
    · ipureintro
      intro K _ j hj
      rw [hset K] at hj; rw [hn] at hj; cases hj
    iframe Hv2; isplitr
    · unfold thrResS; iempintro
    isplitr
    · ipureintro; trivial
    unfold dbIdle; ipureintro; rfl
  · -- the file: its whole state into the row
    have htie : ∀ x : CSt, dbTie js hs 0 (some (i, x)) := fun x K _ j hj => by
      rw [hset K, hi] at hj; cases hj; rfl
    have hsplit : ∀ (m : OsMeta) (bs : List w8) (D : bbolt.Data), m.size = bs.length →
        ⊢ osMeta (L := L) i (DFrac.own 1) m -∗ osBytes (L := L) i 0 (DFrac.own 1) (bs.map durB) -∗
          (dbStOk (L := L) blank (some (i, durSt m bs))) -∗ dbIdle (L := L) blank D (some (i, durSt m bs)) -∗
          |={E}=> ∃ D : bbolt.Data, dbKeepF (L := L) js hs 0 blank D := by
      intro m bs D hsz
      iintro Hm Hb #Hok Hid
      imod ghostVar_alloc (GF := GF) (some (i, durSt m bs) : CState) with ⟨%γ, Hv⟩
      icases (ghostVar_split_half (A := CState) γ 1 _).1 $$ Hv with ⟨Hv1, Hv2⟩
      icases csStartRes_split (L := L) (some (i, durSt m bs))
        (fun i' x e => by cases e; exact ⟨rfl, Nat.le_refl _⟩) $$ [Hm Hb] with ⟨Hi, Ht⟩
      · dsimp only [csStartRes, durSt]; iframe Hm; iexact Hb
      imodintro
      iexists D
      unfold dbKeepF
      iexists γ, some (i, durSt m bs)
      iframe Hv1 Hi Hok
      isplitr
      · ipureintro; exact htie _
      iframe Hv2 Ht Hid
      ipureintro
      show (durSt m bs).Wf
      simp only [CSt.Wf, durSt, List.length_map]
      exact ⟨hsz.symm, Nat.le_refl _, Nat.zero_le _, trivial⟩
    iunfold dbLeftK at Hd
    icases Hd with (Hf | ⟨%D, (⟨Hf, %hD⟩ | ⟨%hbl, Hf⟩)⟩)
    · -- (hF0e S3d) an interrupted `init`'s file as bbolt's crash record gives it
      icases (bbolt.fileInitC_iff (hG := ⟨G, L⟩) i).1 $$ Hf with ⟨%m, %bs, Hm, Hb, %hI⟩
      obtain ⟨-, hsz, hlo, hhi⟩ := bbolt.initImgC_size hI
      iapply hsplit m bs ∅ hsz $$ Hm Hb
      · unfold dbStOk
        imodintro
        iintro %f %hc
        have := durSt_crashed hlo hhi hc
        have hvm : (durSt m bs).vmeta = m := by simp [CSt.vmeta, durSt]
        unfold dbGoodI; ileft; ipureintro; rw [this, hvm]; exact hI
      unfold dbIdle; iexists m, bs; isplitr; · ipureintro; rfl
      ileft; ipureintro; exact ⟨hI, rfl⟩
    · -- a settled image: not empty
      unfold bbolt.fileHoldsMDurC
      icases Hf with ⟨%m, %bs, Hm, Hb, %hm, #Hrc⟩
      obtain ⟨hmaps, hsz, hlo, hhi, hpos, hcut, hxs, himg, hlen⟩ := hm
      iapply hsplit m bs D hsz $$ Hm Hb
      · unfold dbStOk
        imodintro
        iintro %f %hc
        have := durSt_crashed hlo hhi hc
        unfold dbGoodI; iright; iexists D
        rw [this]
        iframe Hrc
        ipureintro; exact ⟨himg, hlen, Or.inr ⟨hpos, hD⟩⟩
      unfold dbIdle; iexists m, bs; isplitr; · ipureintro; rfl
      iright; iframe Hrc
      ipureintro; exact ⟨⟨hmaps, hsz, hlo, hhi, himg, hlen⟩, Or.inl ⟨hpos, hcut, hxs, hD⟩⟩
    · -- any durable image, at `blank`
      unfold bbolt.fileHoldsMDur
      icases Hf with ⟨%m, %bs, Hm, Hb, %hm, #Hrc⟩
      obtain ⟨hmaps, hsz, hlo, hhi, himg, hlen⟩ := hm
      iapply hsplit m bs D hsz $$ Hm Hb
      · unfold dbStOk
        imodintro
        iintro %f %hc
        have := durSt_crashed hlo hhi hc
        unfold dbGoodI; iright; iexists D
        rw [this]
        iframe Hrc
        ipureintro; exact ⟨himg, hlen, Or.inl hbl⟩
      unfold dbIdle; iexists m, bs; isplitr; · ipureintro; rfl
      iright; iframe Hrc
      ipureintro; exact ⟨⟨hmaps, hsz, hlo, hhi, himg, hlen⟩, Or.inr hbl⟩

/-- (hNS H7, N4 (d) rev. 2, 2026-12-08; F-N4-4) **The row's file, taken back** (`dbKeepF_alloc`'s inverse): the whole
ghost variable, and no `db` or its file as `dbLeftK` (at `blank = false` what the crash-mode `Open` takes,
`dbLeftK_open`; at `blank = true` any durable image, for `removeBackendDurably`'s unlink). (hNS H7, T4 rev. 4: the
thread's part is always in the row, so the arm "the row as it is" went.) -/
theorem dbKeepF_take (L : GooseLocalGS GF) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) :
    dbKeepF (L := L) js hs n blank D ⊢ ∃ (γk : GName) (s : CState), ⌜dbTie js hs n s⌝ ∗
      ghostVar γk 1 s ∗ (⌜s = none⌝ ∨ ∃ i, ⌜sIno s = some i⌝ ∗ dbLeftK (hG := ⟨G, L⟩) i blank) := by
  unfold dbKeepF
  iintro ⟨%γk, %s, Hv1, Hi, #Hok, %htie, Hv2, Ht, %hwf, Hid⟩
  iexists γk, s
  isplitr; · ipureintro; exact htie
  isplitl [Hv1 Hv2]
  · iapply (ghostVar_split_half (A := CState) γk 1 s).2; iframe Hv1 Hv2
  rcases s with _ | ⟨i, x⟩
  · ileft; ipureintro; rfl
  iright; iexists i; isplitr; · ipureintro; rfl
  unfold dbIdle
  icases Hid with ⟨%m, %bs, %hx, Hid⟩
  subst hx
  dsimp only [invResS, thrResS, metaRes, durSt]
  icases Hi with ⟨Hm1, Hb1⟩
  icases Ht with ⟨Hm2, Hb2⟩
  ihave Hm := (osMeta_halves (L := L) i m).2 $$ [Hm1 Hm2]
  · iframe Hm1 Hm2
  ihave Hb := (idleBytes_whole (L := L) i ⟨m, bs.map durB, 0, 0, .idle⟩ rfl (Nat.le_refl _)).2 $$ [Hb1 Hb2]
  · iframe Hb1 Hb2
  unfold dbLeftK
  icases Hid with (⟨%hI, -⟩ | ⟨%hm, Hrc, %hD⟩)
  · ileft
    iapply (bbolt.fileInitC_iff (hG := ⟨G, L⟩) i).2
    iexists m, bs; iframe Hm Hb; ipureintro; exact hI
  · obtain ⟨hmaps, hsz, hlo, hhi, himg, hlen⟩ := hm
    iright; iexists D
    rcases hD with ⟨hpos, hcut, hxs, hD⟩ | hbl
    · ileft
      unfold bbolt.fileHoldsMDurC
      isplitl [Hm Hb Hrc]
      · iexists m, bs; iframe Hm Hb Hrc
        ipureintro; exact ⟨hmaps, hsz, hlo, hhi, hpos, hcut, hxs, himg, hlen⟩
      ipureintro; exact hD
    · iright
      isplitr; · ipureintro; exact hbl
      unfold bbolt.fileHoldsMDur
      iexists m, bs; iframe Hm Hb Hrc
      ipureintro; exact ⟨hmaps, hsz, hlo, hhi, himg, hlen⟩

/-- **The row's crash law**: a crash keeping the claim's entries below the bound (the set `K`, as
`crashRest_region'` gives it) whose tree names `db` the file `i` leaves `dbLeftK i blank` at the new generation. -/
theorem dbKeepF_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino) (tt : Bool)
    (V' : Hist) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (Dk : bbolt.Data) (K : Nat → Prop) (i : Ino)
    (hK : ∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y)
    (hent : V'.now.entry js go!"db" = some (.file i)) (hf : hs.valAfter js K go!"db" = some (.file i))
    (hi : i ∉ D) :
    ⊢ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' -∗ dbKeepF (L := L) js hs n blank Dk -∗
      dbLeftK (hG := ⟨G, L'⟩) i blank ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (i :: D) tt V' := by
  iintro Hr Hk
  iunfold dbKeepF at Hk
  icases Hk with ⟨%γk, %s, -, Hs, #Hok, %htie, -, -, -, -⟩
  have hsi := htie K hK i hf
  rcases s with _ | ⟨i', x⟩
  · cases hsi
  cases hsi
  dsimp only [invResS]
  icases Hs with ⟨Hm, Hb⟩
  icases (invBytes_runs (L := L) i x).1 $$ Hb with Hb
  icases metaRes_take Q L L' D tt V' i hi x $$ Hr Hm Hb with ⟨%fo, %hfo, Hf, Hr, -, -⟩
  obtain ⟨hfc, hnm, hseen⟩ := hfo
  obtain ⟨f, rfl⟩ := Option.isSome_iff_exists.1 (hnm ⟨js, go!"db", hent⟩)
  unfold dbStOk
  ihave Hg := Hok $$ %f %hfc
  iframe Hr
  unfold osFileStartO osFileStart
  icases Hf with ⟨Hm', Hb'⟩
  have hfs : f.size = f.contents.length := by simp [OsFile.contents]
  unfold dbGoodI dbLeftK
  icases Hg with (%hg | ⟨%D', %hg, #Hrc⟩)
  · -- (hF0e S3d) `init`'s file, `fileInitC` again at the new generation
    ileft
    iapply (bbolt.fileInitC_iff (hG := ⟨G, L'⟩) i).2
    iexists initMeta f, f.contents
    iframe Hm' Hb'
    ipureintro; exact bbolt.initImgC_crash hg hseen
  · iright
    iexists D'
    obtain ⟨himg, hlen, hD⟩ := hg
    rcases hD with hbl | ⟨hpos, hD⟩
    · iright
      isplitr; · ipureintro; exact hbl
      unfold bbolt.fileHoldsMDur
      iexists initMeta f, f.contents
      iframe Hm' Hb'
      isplitr
      · ipureintro; exact ⟨rfl, hfs, hfs, hfs, himg, hlen⟩
      iapply bbolt.boltImageRcpt_gen G L L' f.contents $$ Hrc
    · ileft
      isplitl [Hm' Hb']
      · unfold bbolt.fileHoldsMDurC
        iexists initMeta f, f.contents
        iframe Hm' Hb'
        isplitr
        · ipureintro
          exact ⟨rfl, hfs, hfs, hfs, hpos, rfl, ⟨[f.size], rfl, fun x hx => by
            rw [List.mem_singleton] at hx; rw [hx]; exact hfs⟩, himg, hlen⟩
        iapply bbolt.boltImageRcpt_gen G L L' f.contents $$ Hrc
      ipureintro; exact hD

end lemmas

end EtcdGrove
end Perennial
