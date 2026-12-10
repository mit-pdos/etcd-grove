/- Lean-first (no Rocq counterpart).

# A first start's leftovers, settled (B4 S10, 2026-12-04; `notes/etcd-crash-b4.md` §10.1)

Internal derived definitions over the trusted ones of `BootLeft.lean` (which do not change): each claim the trusted
text holds on the data directory's names (`dd`'s, `member`'s, `member/snap`'s) **settled**, i.e. every crash of the
claim's history leaves its current entries (`namesSettled`: `valAfter j K b = cur !! b` at every kept set `K`). Where
the claims arise this holds: at the deployment's start (`walAreasFresh_boot`, an empty log: `namesOf_nil_settled`)
and at a crash (the next generation's claims are `namesOf V'` with `V'.2 = []`). Nothing writes the data directory
between the generation's start and the keep slot's allocation, so the allocation (`srvKeepFirst_alloc`) finds the
claims settled and can put them into the slot in a crash-stable shape (`dataLeftH`).

The trusted definitions bind the claims existentially (the nested ones inside `dataLeft`/`memberLeft`), so the
settled fact cannot be a separate `∗`-conjunct beside `wal.bootResLeftD cfg` (it would have to name the claims'
histories): it is a conjunct at each claim's binder, in a derived definition that entails the trusted one
(`wal.bootResLeftD0_D`, `wal.bootRes0_bootRes`): it only strengthens, the trusted text is untouched.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- **A settled claim** on the names of the directory `j`: every crash of its history, whatever entries it keeps,
leaves the names as they are now. -/
def namesSettled (j : Fs.Ino) (h : Fs.NamesH) : Prop :=
  ∀ (K : Nat → Prop) (b : GoString), h.valAfter j K b = h.cur !! b

/-- A claim with nothing logged and its boot entries its current ones is settled. -/
theorem namesSettled_of_nil (j : Fs.Ino) (h : Fs.NamesH) (he : h.ents = []) (hb : h.boot = h.cur) :
    namesSettled j h := by
  intro K b
  unfold Fs.NamesH.valAfter
  rw [he, hb]
  rfl

/-- **A generation's claim with an empty log is settled** (the deployment's start, the claims after a crash). -/
theorem namesOf_nil_settled (V : Fs.Hist) (hV : V.2 = []) (j : Fs.Ino) (N : Fs.NameSet) :
    namesSettled j (Fs.namesOf V j N) := by
  obtain ⟨m, l⟩ := V
  simp only at hV
  subst hV
  apply namesSettled_of_nil
  · unfold Fs.namesOf; simp
  · unfold Fs.namesOf; simp [Fs.Hist.now, Fs.Hist.ops, Fs.replay]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

section inst
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- (hNS H7, N4 (d), 2026-12-08) **`dbLeft` without its first arm** (an interrupted plain `init`'s bytes,
`bbolt.initLeft`): the leftovers of first starts whose backend opens in crash mode, which a crash in `init` leaves as
bbolt's crash record gives it (`bbolt.fileInitC`), never as `initLeft`'s bytes. What the keep slot's `db` row admits
(`dbGoodI`); the deployment's first generation has no `db`, and every later one has the previous slot's crash's
(`dbKeepF_crash`, the backend keep's), so the settled leftovers (`snapLeft0`) carry it. Entails `dbLeft`
(`dbLeftK_left`), which is unchanged. (hNS H7, N4 (d) rev. 2, 2026-12-08, proposed) At `blank = false` its image is
settled (`fileHoldsMDurC`: no sync cut, the crash sizes known, not empty), what the crash-mode `Open` takes
(`dbLeftK_open`); at `blank = true` any durable image (`fileHoldsMDur`), which only `removeBackendDurably` sees. -/
def dbLeftK (i : Fs.Ino) (blank : Bool) : IProp GF :=
  iprop(bbolt.fileInitC i ∨
    ∃ D : bbolt.Data,
      (bbolt.fileHoldsMDurC i D ∗
        ⌜D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅⌝) ∨
      (⌜blank = true⌝ ∗ bbolt.fileHoldsMDur i D))

theorem dbLeftK_left (i : Fs.Ino) (blank : Bool) : dbLeftK (GF := GF) i blank ⊢ dbLeft i blank := by
  unfold dbLeftK dbLeft
  iintro (H | ⟨%D, (⟨H, %hD⟩ | ⟨%hb, H⟩)⟩)
  · iright; ileft; iexact H
  · iright; iright; iexists D
    -- `bbolt.fileHoldsMDurC_dur`'s steps (its section takes `go.Semantics`, which this one has not)
    unfold bbolt.fileHoldsMDurC bbolt.fileHoldsMDur
    icases H with ⟨%m, %bs, Hm, Hb, %h, Hr⟩
    obtain ⟨h1, h2, h3, h4, -, -, -, h7, h8⟩ := h
    isplitl [Hm Hb Hr]
    · iexists m, bs
      iframe Hm Hb Hr
      ipureintro; exact ⟨h1, h2, h3, h4, h7, h8⟩
    ipureintro; exact Or.inr hD
  · iright; iright; iexists D; iframe H; ipureintro; exact Or.inl hb

/-- (hNS H7, N4 (d) rev. 2) **A non-blank leftover is what the crash-mode `Open` takes**: a settled database of the
first start's data (`fileHoldsMDurCI`'s first arm) or a partly initialized one at the empty data. -/
theorem dbLeftK_open (i : Fs.Ino) : dbLeftK (GF := GF) i false ⊢ ∃ D : bbolt.Data, bbolt.fileHoldsMDurCI i D ∗
    ⌜D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅⌝ := by
  unfold dbLeftK bbolt.fileHoldsMDurCI
  iintro (H | ⟨%D, (⟨H, %hD⟩ | ⟨%hb, -⟩)⟩)
  · iexists ∅; isplitl [H]
    · iright; iframe H; ipureintro; rfl
    ipureintro; exact Or.inl rfl
  · iexists D; iframe %hD; ileft; iexact H
  · cases hb

/-- (hNS H7, N4 (d)) **`snapLeft` with `db` as `dbLeftK`** (the settled leftovers' snapshot directory). -/
def snapLeft0 (js : Fs.Ino) (hs : Fs.NamesH) (blank : Bool) : IProp GF :=
  iprop(⌜namesIn hs [go!".touch", go!"db"]⌝ ∗ touchLeft hs ∗
    (⌜hs.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜hs.cur !! go!"db" = some (.file i)⌝ ∗ dbLeftK i blank) ∗
    ⌜∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ some (.dir J')⌝)

/-- (#85, 2026-12-10, coordinator-E #85 7589083034) **`snapLeft`'s name-length fact, from a settled claim**: a crash
of a settled claim keeps its current names (`namesSettled`), which are `.touch` and `db` alone (`namesIn`). The
discharge of the conjunct at its producers (`snapLeft0_left`, from `memberLeft0`'s `namesSettled js hs`). -/
theorem snapLeft_len_of_settled (js : Fs.Ino) (hs : Fs.NamesH) (hn : namesIn hs [go!".touch", go!"db"])
    (hset : namesSettled js hs) :
    ∀ (b : GoString) (K : Nat → Prop), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ none → b.length ≤ 255 := by
  intro b K _ hv
  rw [hset K b] at hv
  have hb := hn b (Option.isSome_iff_ne_none.mpr hv)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> decide

/-- (#85 bdG, 2026-12-10; coordinator-E #85 7590110267 (1)) **Every snapshot index's name is free in every
crash state of a settled claim** whose current names are `.touch` and `db`: the discharge of the fact
`bootLeft.snapS.law` needs at a found snapshot directory (`snapFreeAll`'s `nameCrash … (· = none)`). -/
theorem snapLeft_idx_of_settled (js : Fs.Ino) (hs : Fs.NamesH) (hn : namesIn hs [go!".touch", go!"db"])
    (hset : namesSettled js hs) :
    ∀ (i : w64) (K : Nat → Prop), hs.valAfter js K (snap.snapDBName i) = none := by
  intro i K
  rw [hset K]
  cases hc : hs.cur !! snap.snapDBName i with
  | none => rfl
  | some v =>
    have hb := hn _ (by rw [hc]; rfl)
    have hl : (snap.snapDBName i).length = 24 := by simp [snap.snapDBName, WalFs.hex16]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h <;> rw [h] at hl <;> exact absurd hl (by decide)

theorem snapLeft0_left (js : Fs.Ino) (hs : Fs.NamesH) (blank : Bool) (hset : namesSettled js hs) :
    snapLeft0 (GF := GF) js hs blank ⊢ snapLeft js hs blank := by
  unfold snapLeft0 snapLeft
  iintro ⟨%hn, Ht, Hdb, %hnd⟩
  isplitr [Ht Hdb]
  · ipureintro; exact hn
  iframe Ht
  isplitl [Hdb]
  · icases Hdb with (%h0 | ⟨%i, %hi, H⟩)
    · ileft; ipureintro; exact h0
    · iright; iexists i
      isplitr
      · ipureintro; exact hi
      iapply dbLeftK_left $$ H
  isplitr
  · ipureintro; exact hnd
  isplitr
  · ipureintro; exact snapLeft_len_of_settled js hs hn hset
  ipureintro; exact snapLeft_idx_of_settled js hs hn hset

/-- `memberLeft`, the snapshot directory's claim settled; (hNS H7, N4 (d)) its `db` as `dbLeftK` (`snapLeft0`).
(hNS H7, N3 rev. 5, 2026-12-08) The claim is a new generation's, nothing logged (`namesOf` at an empty log), so the
slot's `db` row starts at `dbDurOk` (no entry writes `db`). -/
def memberLeft0 (hm : Fs.NamesH) (blank : Bool) : IProp GF :=
  iprop(⌜namesIn hm [go!".touch", go!"snap"]⌝ ∗ touchLeft hm ∗
    (⌜hm.cur !! go!"snap" = none ∧ blank = false⌝ ∨
     ∃ (js : Fs.Ino) (hs : Fs.NamesH), ⌜hm.cur !! go!"snap" = some (.dir js) ∧ namesSettled js hs ∧ hs.ents = []⌝ ∗
       Fs.osNames js (.except []) (DFrac.own 1) hs ∗ snapLeft0 js hs blank))

/-- `dataLeft`, the member directory's claim (and below it the snapshot directory's) settled. -/
def dataLeft0 (h : Fs.NamesH) (blank : Bool) : IProp GF :=
  iprop(⌜namesIn h [go!".touch", go!"member"]⌝ ∗ touchLeft h ∗
    (⌜h.cur !! go!"member" = none ∧ blank = false⌝ ∨
     ∃ (jm : Fs.Ino) (hm : Fs.NamesH), ⌜h.cur !! go!"member" = some (.dir jm) ∧ namesSettled jm hm⌝ ∗
       Fs.osNames jm (.except []) (DFrac.own 1) hm ∗ memberLeft0 hm blank))

theorem memberLeft0_left (hm : Fs.NamesH) (blank : Bool) :
    memberLeft0 (GF := GF) hm blank ⊢ memberLeft hm blank := by
  unfold memberLeft0 memberLeft
  iintro ⟨%hn, Ht, (%hs | ⟨%js, %hs, %h1, Hn, Hl⟩)⟩
  · iframe Ht; isplitr
    · ipureintro; exact hn
    ileft; ipureintro; exact hs
  · iframe Ht; isplitr
    · ipureintro; exact hn
    iright; iexists js, hs; iframe Hn
    isplitr [Hl]
    · ipureintro; exact h1.1
    iapply (snapLeft0_left js hs blank h1.2.1) $$ Hl

theorem dataLeft0_left (h : Fs.NamesH) (blank : Bool) :
    dataLeft0 (GF := GF) h blank ⊢ dataLeft h blank := by
  unfold dataLeft0 dataLeft
  iintro ⟨%hn, Ht, (%hs | ⟨%jm, %hm, %h1, Hn, Hl⟩)⟩
  · iframe Ht; isplitr
    · ipureintro; exact hn
    ileft; ipureintro; exact hs
  · iframe Ht; isplitr
    · ipureintro; exact hn
    iright; iexists jm, hm; iframe Hn
    isplitr [Hl]
    · ipureintro; exact h1.1
    iapply memberLeft0_left $$ Hl

/-- A data directory with no names has no leftovers (settled: no nested claim). -/
theorem dataLeft0_empty (h : Fs.NamesH) (hn : ∀ b, h.cur !! b = none) : ⊢ dataLeft0 (GF := GF) h false := by
  unfold dataLeft0 touchLeft
  isplitr
  · ipureintro; intro b hb; rw [hn b] at hb; simp at hb
  isplitr
  · ileft; ipureintro; exact hn _
  ileft; ipureintro; exact ⟨hn _, rfl⟩

/-- (B4 S14, 2026-12-04, `notes/etcd-crash-b4.md` S13's wiring) **`snapLeft` without `db`'s file**, the callee's side
of a first start's slot: the names' shapes and the probe's leftover, `db` absent or a file, whose resources (`dbLeft`)
are in the slot's `db` row (`dataKeepF` at `e = false`, `dbKeepF`). -/
def snapLeftK (js : Fs.Ino) (hs : Fs.NamesH) : IProp GF :=
  iprop(⌜namesIn hs [go!".touch", go!"db"]⌝ ∗ touchLeft hs ∗
    ⌜hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)⌝ ∗
    ⌜∀ (b : GoString) (K : Nat → Prop) (J' : Fs.Ino), (Fs.NameSet.except snap.snapDirNames).Mem b →
      hs.valAfter js K b ≠ some (.dir J')⌝)

/-- `snapLeft` gives `snapLeftK` (`db`'s file dropped). -/
theorem snapLeft_K (js : Fs.Ino) (hs : Fs.NamesH) (blank : Bool) :
    snapLeft (GF := GF) js hs blank ⊢ snapLeftK js hs := by
  unfold snapLeft snapLeftK
  iintro ⟨%hn, Ht, Hdb, %hnd, -, -⟩
  iframe Ht
  isplitr
  · ipureintro; exact hn
  isplitr [] -- the `db` name
  · icases Hdb with (%h0 | ⟨%i, %hi, -⟩)
    · ipureintro; exact .inl h0
    · ipureintro; exact .inr ⟨i, hi⟩
  ipureintro; exact hnd

/-- (B4 S10, `notes/etcd-crash-b4.md` §10.1's open point) **`memberLeft` with half of the snapshot directory's
claim**, the callee's side of a first start's slot (the other half in the slot's `dataKeepF`). (B4 S14) `snapLeftK`:
`db`'s file is in the slot's `db` row. -/
def memberLeftK (hm : Fs.NamesH) (blank : Bool) : IProp GF :=
  iprop(⌜namesIn hm [go!".touch", go!"snap"]⌝ ∗ touchLeft hm ∗
    (⌜hm.cur !! go!"snap" = none ∧ blank = false⌝ ∨
     ∃ (js : Fs.Ino) (hs : Fs.NamesH), ⌜hm.cur !! go!"snap" = some (.dir js)⌝ ∗
       Fs.osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗ snapLeftK js hs))

/-- (B4 S10) **`dataLeft` with half of the nested claims** (the callee's side; the slot holds the other halves). -/
def dataLeftK (h : Fs.NamesH) (blank : Bool) : IProp GF :=
  iprop(⌜namesIn h [go!".touch", go!"member"]⌝ ∗ touchLeft h ∗
    (⌜h.cur !! go!"member" = none ∧ blank = false⌝ ∨
     ∃ (jm : Fs.Ino) (hm : Fs.NamesH), ⌜h.cur !! go!"member" = some (.dir jm)⌝ ∗
       Fs.osNames jm (.except []) (DFrac.own (1 : Qp).half) hm ∗ memberLeftK hm blank))

/-- A whole claim is two halves. -/
theorem osNames_halves (j : Fs.Ino) (N : Fs.NameSet) (h : Fs.NamesH) :
    Fs.osNames (GF := GF) j N (DFrac.own 1) h ⊢
      Fs.osNames (GF := GF) j N (DFrac.own (1 : Qp).half) h ∗
      Fs.osNames (GF := GF) j N (DFrac.own (1 : Qp).half) h := by
  have e := (Fs.osNames_frac (GF := GF) j N (1 : Qp).half (1 : Qp).half h).1
  rwa [Qp.half_add_half] at e

theorem memberLeft_K (hm : Fs.NamesH) (blank : Bool) : memberLeft (GF := GF) hm blank ⊢ memberLeftK hm blank := by
  unfold memberLeft memberLeftK
  iintro ⟨%hn, Ht, (%hs | ⟨%js, %hs, %h1, Hn, Hl⟩)⟩
  · iframe Ht; isplitr
    · ipureintro; exact hn
    ileft; ipureintro; exact hs
  · iframe Ht; isplitr
    · ipureintro; exact hn
    icases osNames_halves js _ hs $$ Hn with ⟨Hn, -⟩
    iright; iexists js, hs; iframe Hn
    isplitr [Hl]
    · ipureintro; exact h1
    iapply snapLeft_K $$ Hl

theorem dataLeft_K (h : Fs.NamesH) (blank : Bool) : dataLeft (GF := GF) h blank ⊢ dataLeftK h blank := by
  unfold dataLeft dataLeftK
  iintro ⟨%hn, Ht, (%hs | ⟨%jm, %hm, %h1, Hn, Hl⟩)⟩
  · iframe Ht; isplitr
    · ipureintro; exact hn
    ileft; ipureintro; exact hs
  · iframe Ht; isplitr
    · ipureintro; exact hn
    icases osNames_halves jm _ hm $$ Hn with ⟨Hn, -⟩
    iright; iexists jm, hm; iframe Hn
    isplitr [Hl]
    · ipureintro; exact h1
    iapply memberLeft_K $$ Hl

end inst

/-- (B4 S10, 2026-12-04; `notes/etcd-crash-b4.md` §10.1's open point) **The data directory's leftovers on the callee's
side of a first start's slot**: `dataAreaLeft` with half of each claim on the data directory's names (`dd`'s and the
nested ones, `dataLeftK`), the files (`.touch` probes, `db`) whole. The slot's `.first false` row holds the other
halves (`dataKeepF`), so the files are tied to the slot's claims by agreement (`osNames_agree`). -/
def dataAreaLeftK (d : GoString) (blank : Bool) : IProp GF :=
  iprop(∃ (S : ExtSemantics Fs.fsExt) (ok : Fs.FsSemOk (S := S)) (has : HasExt Fs.fsExt) (R : Fs.Roots)
      (j : Fs.Ino) (h : Fs.NamesH),
    ⌜cleanAbsPath d ∧ d.length < 4096⌝ ∗
    (letI := S; letI := ok; letI := has
     iprop(Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d (DFrac.own 1) j ∗
      Fs.osCallPerm (Fs.callKey R d) 1 ∗ Fs.osNames j (.except []) (DFrac.own (1 : Qp).half) h ∗
      dataLeftK h blank)))

/-- The whole claims give the callee's halves (the other halves dropped). -/
theorem dataAreaLeft_K (d : GoString) (blank : Bool) : dataAreaLeft (GF := GF) d blank ⊢ dataAreaLeftK d blank := by
  unfold dataAreaLeft dataAreaLeftK
  iintro ⟨%S, %ok, %has, %R, %j, %h, %hp, Hd⟩
  iexists S, ok, has, R, j, h
  isplitr [Hd]
  · ipureintro; exact hp
  letI := S; letI := ok; letI := has
  icases Hd with ⟨Hinv, Hsh, Hab, Hp, Hc, Hn, Hl⟩
  icases osNames_halves j _ h $$ Hn with ⟨Hn, -⟩
  iframe Hinv Hsh Hab Hp Hc Hn
  iapply dataLeft_K $$ Hl

/-- `dataAreaLeftA`, the claims settled. -/
def dataAreaLeftA0 (a : WalA GF) (d : GoString) (blank : Bool) : IProp GF :=
  iprop(∃ (jd : Fs.Ino) (h : Fs.NamesH),
    ⌜(d, jd) ∈ a.R ∧ d ≠ a.r ∧ cleanAbsPath d ∧ d.length < 4096 ∧ namesSettled jd h⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osInv ∗ Fs.osSharedInv a.R ∗ Fs.osAboveInv ∗ Fs.osPathS a.R d (DFrac.own 1) jd ∗
      Fs.osCallPerm (Fs.callKey a.R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h ∗ dataLeft0 h blank)))

/-- `memberAreasLeft`, the data directory's claims settled; (B4 S24) the WAL area's root a root of its roots
(the deployment's, `etcdWalAreas`; kept across a crash, for the keep slot's `.first false` row). -/
def memberAreasLeft0 (d : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜(a.r, a.jr) ∈ a.R⌝ ∗
    ((walAreaFreshA a (srvWalDirOf d) ∗ dataAreaLeftA0 a d false) ∨
     (walAreaBlankA a (srvWalDirOf d) ∗ dataAreaLeftA0 a d true) ∨
     (walAreaUnnamedA a (srvWalDirOf d) ∗ dataAreaLeftA0 a d false)))

/-- **`wal.bootResLeftD`, the data directory's claims settled** (B4 S10; what `memberFirstL` carries). -/
def wal.bootResLeftD0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ memberAreasLeft0 cfg.DataDir')

/-- `memberAreasFresh`, the data directory's claim settled; (B4 S24) the WAL area's root a root of its roots. -/
def memberAreasFresh0 (d : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, ⌜(a.r, a.jr) ∈ a.R⌝ ∗ walAreaFreshA a (srvWalDirOf d) ∗ ∃ (jd : Fs.Ino) (h : Fs.NamesH),
    ⌜(d, jd) ∈ a.R ∧ d ≠ a.r ∧ cleanAbsPath d ∧ d.length < 4096 ∧ (∀ b, h.cur !! b = none) ∧
      namesSettled jd h⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osInv ∗ Fs.osSharedInv a.R ∗ Fs.osAboveInv ∗ Fs.osPathS a.R d (DFrac.own 1) jd ∗
      Fs.osCallPerm (Fs.callKey a.R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h)))

/-- **`wal.bootRes`, the data directory's claim settled** (B4 S10; what `memberFirst` carries). -/
def wal.bootRes0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ memberAreasFresh0 cfg.DataDir')

theorem dataAreaLeftA0_A (a : WalA GF) (d : GoString) (blank : Bool) :
    dataAreaLeftA0 a d blank ⊢ dataAreaLeftA a d blank := by
  unfold dataAreaLeftA0 dataAreaLeftA
  iintro ⟨%jd, %h, %hp, Hd⟩
  iexists jd, h
  isplitr [Hd]
  · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  letI := a.ext; letI := a.semOk; letI := a.has
  icases Hd with ⟨Hinv, Hsh, Hab, Hp, Hc, Hn, Hl⟩
  iframe Hinv Hsh Hab Hp Hc Hn
  iapply dataLeft0_left $$ Hl

/-- **The settled form entails the trusted one.** -/
theorem wal.bootResLeftD0_D (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) :
    wal.bootResLeftD0 (GF := GF) cfg ⊢ wal.bootResLeftD cfg cl := by
  unfold wal.bootResLeftD0 wal.bootResLeftD memberAreasLeft0 memberAreasLeft
  iintro ⟨%hw, %a, -, (⟨Hf, Hd⟩ | ⟨Hf, Hd⟩ | ⟨Hf, Hd⟩)⟩
  · isplitr
    · ipureintro; exact hw
    iexists a; ileft; iframe Hf; iapply dataAreaLeftA0_A $$ Hd
  · isplitr
    · ipureintro; exact hw
    iexists a; iright; ileft; iframe Hf; iapply dataAreaLeftA0_A $$ Hd
  · isplitr
    · ipureintro; exact hw
    iexists a; iright; iright; ileft; iframe Hf; iapply dataAreaLeftA0_A $$ Hd

theorem memberAreasFresh0_fresh (d : GoString) : memberAreasFresh0 (GF := GF) d ⊢ memberAreasFresh d := by
  unfold memberAreasFresh0 memberAreasFresh
  iintro ⟨%a, -, Hw, %jd, %h, %hp, Hd⟩
  iexists a; iframe Hw; iexists jd, h; iframe Hd
  ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩

/-- **The settled fresh form entails the trusted one.** -/
theorem wal.bootRes0_bootRes [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    wal.bootRes0 (GF := GF) cfg ⊢ wal.bootRes cfg := by
  refine Iris.BI.Entails.trans ?_ (wal.bootRes_iff cfg).2
  unfold wal.bootRes0
  iintro ⟨%hw, Ha⟩
  isplitr
  · ipureintro; exact hw
  iapply memberAreasFresh0_fresh $$ Ha

/-- The fresh areas, settled, are settled leftovers (case (A) with no name). -/
theorem memberAreasFresh0_left0 (d : GoString) : memberAreasFresh0 (GF := GF) d ⊢ memberAreasLeft0 d := by
  unfold memberAreasFresh0 memberAreasLeft0
  iintro ⟨%a, %hr, Hw, %jd, %h, %hp, Hd⟩
  iexists a
  isplitr; · ipureintro; exact hr
  ileft
  iframe Hw
  unfold dataAreaLeftA0
  iexists jd, h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  isplitr [Hd]
  · ipureintro; exact ⟨h1, h2, h3, h4, h6⟩
  letI := a.ext; letI := a.semOk; letI := a.has
  icases Hd with ⟨Hinv, Hsh, Hab, Hp, Hc, Hn⟩
  iframe Hinv Hsh Hab Hp Hc Hn
  iapply dataLeft0_empty h h5

/-- **`wal.bootRes0 cfg ⊢ wal.bootResLeftD0 cfg`** (`wal.bootRes_bootResLeftD`, settled). -/
theorem wal.bootRes0_bootResLeftD0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    wal.bootRes0 (GF := GF) cfg ⊢ wal.bootResLeftD0 cfg := by
  unfold wal.bootRes0 wal.bootResLeftD0
  iintro ⟨%hw, Ha⟩
  isplitr
  · ipureintro; exact hw
  iapply memberAreasFresh0_left0 $$ Ha

end defs

end EtcdGrove
end Perennial

end
