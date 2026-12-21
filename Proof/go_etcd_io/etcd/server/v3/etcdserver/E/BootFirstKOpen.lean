/- Lean-first (no Rocq counterpart).

# The crash-mode first start's step 10: the backend's open committed in the slot (hNS H7, T4 rev. 4)

(`notes/n3/h7-composition-plan.md` §2, row 10; composition draft §10.2, §12.2.) `bootstrapBackend.spec`'s first arm
takes a crash-mode file input `newFileM` for `member/snap/db`: code's half `qo := ½` of the snapshot directory's
claim `(js, .except [])`, and an `osAUnc` lending the other half `r := ½` with the file as a crash leaves it
(`openFileC`) and the payload, committed with the open's record. The lender is the slot's data row, before the
backend's move (`.first false false false`):
* `crOutH` and its lemmas: the row's claim after the open's outcome (nothing created, or `db` created at `i`), with the
  data directory's shape (`dataLeftH_crOut`) and the name pending at the open's inode (`crOutH_pend`);
* `dbKeepF_lendFile`: the `db` row's file (`fileHoldsMDurCI` at the row's data), with a wand putting it back;
* `bootFirstK_openAU`: the update itself, the slot opened inside; its commit moves the row to `dbOpenF` (the open's
  record and crashed-side token, `£ 2`, `γc` and `srvOpenLeftLaw`), shoots `γk` at the open's inode and moves both
  halves of `γdr` to the outcome's claim;
* `dbKeepF_lendOpen`: the row's file for the open, at `openD0` (the row's data at a file, `∅` otherwise), tied to the
  claim's `db` by every write of `db` below a committed `n0`;
* `bootFirstK_peekPre`: a slot open before the call, reading the row's data as a pre-image (`bkPreImage`);
* `bootFirstK_newFileM`: the file input (`Exist`'s claim, `existHalfPre` on `js`, plus the update);
* `bootFirstK_step10`: `bootstrapBackend(cfg, false)` at that input, over `bootstrapBackend.spec` and
  `existHalf.law`. What is left of the row: the flip (`srvKeepFirst_flipE`) at `bootFirstKOpenQo`.

Defs tier: lemmas only (the wrapper takes its callees' specs as hypotheses).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.E.BootFirstKRm
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistHalf
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- The row's claim on `js` after the open's outcome `oc` (`crOut`'s, at the names `.except []`): nothing created, or
`db` created at `i`. -/
def crOutH (js : Ino) (hs : NamesH) : Option (Nat × Nat × Ino) → NamesH
  | none => hs
  | some (x, s, i) => hs.log x (crEnt js go!"db" i s) (<[go!"db" := .file i]> hs.cur)

theorem crEnt_writes (js i : Ino) (s : Nat) (b : GoString) (hw : (crEnt js go!"db" i s).op.Writes js b) :
    b = go!"db" := by
  rcases hw with hw | ⟨j0, b0, hw⟩
  · simp [crEnt, MetaOp.slots] at hw; exact hw
  · simp [crEnt] at hw

/-- After the open, each name of `js` but `db` holds what it held. -/
theorem crOutH_valAfter_ne (js : Ino) (hs : NamesH) (oc : Option (Nat × Nat × Ino)) (K : Nat → Prop) (b : GoString)
    (hb : b ≠ go!"db") : (crOutH js hs oc).valAfter js K b = hs.valAfter js K b := by
  rcases oc with _ | ⟨x, s, i⟩
  · rfl
  exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hb (crEnt_writes js i s b h.2))

/-- After the open, `db` holds what it held, or the created file. -/
theorem crOutH_valAfter_db (js : Ino) (hs : NamesH) (oc : Option (Nat × Nat × Ino)) (K : Nat → Prop) :
    (crOutH js hs oc).valAfter js K go!"db" = hs.valAfter js K go!"db" ∨
      ∃ x s i, oc = some (x, s, i) ∧ (crOutH js hs oc).valAfter js K go!"db" = some (.file i) := by
  rcases oc with _ | ⟨x, s, i⟩
  · left; rfl
  have hw : (crEnt js go!"db" i s).op.Writes js go!"db" := .inl (by simp [crEnt, MetaOp.slots])
  by_cases hK : K x
  · right; refine ⟨x, s, i, rfl, ?_⟩
    simp only [crOutH]
    rw [NamesH.valAfter_log_last' _ _ _ _ _ _ _ hK hw]
    exact GMap.lookup_insert_eq _ _ _
  · left; exact NamesH.valAfter_log_skip' _ _ _ _ _ _ _ (fun h => hK h.1)

/-- The open's entries are the claim's, and one more. -/
theorem crOutH_ents (js : Ino) (hs : NamesH) (oc : Option (Nat × Nat × Ino)) :
    ∀ xe ∈ hs.ents, xe ∈ (crOutH js hs oc).ents := by
  intro xe hxe
  rcases oc with _ | ⟨x, s, i⟩
  · exact hxe
  · simp [crOutH, NamesH.log, hxe]

/-- **The open keeps the data directory's shape**: `db` names a file or what it named. -/
theorem dataLeftH_crOut (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) (n : Nat)
    (blank : Bool) (oc : Option (Nat × Nat × Ino)) (hH : dataLeftH jd cd (some (jm, cm, some (js, hs))) n blank) :
    dataLeftH jd cd (some (jm, cm, some (js, crOutH js hs oc))) n blank := by
  intro K hK
  have hK' : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs))), ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y := by
    intro c hc y e E hm hy
    simp only [dataHs, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | hc) | hc
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · exact hK c (by simp [dataHs, hc]) y e E hm hy
    · rw [hc] at hm
      exact hK (crOutH js hs oc) (by simp [dataHs]) y e E (crOutH_ents js hs oc _ hm) hy
  obtain ⟨h1, h2, h3⟩ := hH K hK'
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm', cm', ss, hms, hjm, h4, h5, h6⟩
  · exact .inl h3
  simp only [Option.some.injEq, Prod.mk.injEq] at hms
  obtain ⟨rfl, rfl, rfl⟩ := hms
  refine .inr ⟨jm, cm, _, rfl, hjm, h4, h5, ?_⟩
  rcases h6 with h6 | ⟨js', hs', hss, hjs, h7, h8, h9, h10⟩
  · exact .inl h6
  simp only [Option.some.injEq, Prod.mk.injEq] at hss
  obtain ⟨rfl, rfl⟩ := hss
  have hv : ∀ b, (crOutH js hs oc).valAfter js K b = hs.valAfter js K b ∨
      (b = go!"db" ∧ ∃ i, (crOutH js hs oc).valAfter js K b = some (.file i)) := by
    intro b
    by_cases hb : b = go!"db"
    · subst hb
      rcases crOutH_valAfter_db js hs oc K with he | ⟨x, s, i, -, he⟩
      · exact .inl he
      · exact .inr ⟨rfl, i, he⟩
    · exact .inl (crOutH_valAfter_ne js hs oc K b hb)
  refine .inr ⟨js, _, rfl, hjs, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases hv b with he | ⟨rfl, -⟩
    · rw [he] at hb; exact h7 b hb
    · simp
  · have ht : (crOutH js hs oc).valAfter js K go!".touch" = hs.valAfter js K go!".touch" :=
      crOutH_valAfter_ne js hs oc K _ (by decide)
    unfold touchP at h8 ⊢; rw [ht]; exact h8
  · rcases hv go!"db" with he | ⟨-, i, he⟩
    · rw [he]; exact h9
    · exact .inr ⟨i, he⟩
  · intro b J' hb
    rcases hv b with he | ⟨-, i, he⟩
    · rw [he]; exact h10 b J' hb
    · rw [he]; simp

/-- **The name pending at the open's inode**: every crash keeping the claim's entries below the bound finds `db` absent
or the open's file, when every earlier write of `db` is below the bound and the outcome names `i0` (`crIno`). -/
theorem crOutH_pend (js : Ino) (hs : NamesH) (n : Nat) (oc : Option (Nat × Nat × Ino)) (i0 : Ino)
    (hcoh : HistCoh hs js (.except [])) (hwb : dbWritesBelow js hs n) (hcr : crIno go!"db" hs oc i0)
    (hnone : ∀ x s i, oc = some (x, s, i) → hs.cur !! go!"db" = none) :
    ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ (crOutH js hs oc).ents → y < n → K y) →
      pendNamed i0 ((crOutH js hs oc).valAfter js K go!"db") := by
  intro K hK
  have hold : hs.valAfter js K go!"db" = hs.cur !! go!"db" := by
    rw [valAfter_congr_writes hs js K (fun _ => True) _
      (fun xe hxe hw => ⟨fun _ => trivial, fun _ => hK xe.1 xe.2.1 xe.2.2 (crOutH_ents js hs oc _ hxe)
        (hwb xe hxe hw)⟩)]
    exact hcoh.2 _ (fun _ _ => trivial) _ (by simp [NameSet.Mem])
  unfold pendNamed
  rcases crOutH_valAfter_db js hs oc K with he | ⟨x, s, i, rfl, he⟩
  · rw [he, hold]
    rcases oc with _ | ⟨x, s, i⟩
    · right; exact hcr
    · left; exact hnone x s i rfl
  · rw [he]; right
    simp only [crIno] at hcr
    rw [hcr]

end pure

section dbfile
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

instance thrResS_timeless' (L : GooseLocalGS GF) (s : CState) : Timeless (thrResS (L := L) s) := by
  rcases s with _ | ⟨i, s⟩
  · unfold thrResS; infer_instance
  · rcases s with ⟨m, bs, fa, fb, _ | ⟨t, off, data, n⟩ | ⟨t, sz, n⟩⟩ <;> unfold thrResS thrBytes <;> dsimp only <;>
      infer_instance

instance dbStOk_timeless (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (blank : Bool)
    (s : CState) : Timeless (dbStOk (L := L) blank s) := by
  rcases s with _ | ⟨i, x⟩ <;> unfold dbStOk
  · infer_instance
  · unfold dbGoodI; infer_instance

instance dbIdle_timeless (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (blank : Bool)
    (D : bbolt.Data) (s : CState) : Timeless (dbIdle (L := L) blank D s) := by
  rcases s with _ | ⟨i, x⟩ <;> unfold dbIdle <;> infer_instance

/-- (hNS H7, step 10) **The `db` row is timeless**: a slot open hands its file over at once. -/
instance dbKeepF_timeless (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino)
    (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) : Timeless (dbKeepF (L := L) js hs n blank D) := by
  unfold dbKeepF; infer_instance

/-- **A durable file back into the row** at the state ghost `γk` (both halves), at `blank = false`: the file as
`fileHoldsMDurCI i D` with `D` empty or the meta bucket (`dbLeftK`'s), the state's inode `i` tied to the claim
(`dbTie`). -/
theorem dbKeepF_ofFile (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino)
    (hs : NamesH) (n : Nat) (D : bbolt.Data) (γk : GName) (s0 : CState) (i : Ino)
    (htie : ∀ x : CSt, dbTie js hs n (some (i, x)))
    (hD : D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅) :
    ⊢ ghostVar γk (1 : Qp).half s0 -∗ ghostVar γk (1 : Qp).half s0 -∗
      bbolt.fileHoldsMDurCI (hG := ⟨G, L⟩) i D ==∗ dbKeepF (L := L) js hs n false D := by
  haveI : ∀ bs, Persistent (bbolt.boltImageRcpt (hG := ⟨G, L⟩) bs) :=
    fun bs => bbolt.boltImageRcpt_persistent (hG := ⟨G, L⟩) (sem := sem) bs
  iintro Hv1 Hv2 Hf
  have hsplit : ∀ (m : OsMeta) (bs : List w8), m.size = bs.length →
      ⊢ osMeta (L := L) i (DFrac.own 1) m -∗ osBytes (L := L) i 0 (DFrac.own 1) (bs.map durB) -∗
        ghostVar γk (1 : Qp).half s0 -∗ ghostVar γk (1 : Qp).half s0 -∗
        (dbStOk (L := L) false (some (i, durSt m bs))) -∗ dbIdle (L := L) false D (some (i, durSt m bs)) ==∗
        dbKeepF (L := L) js hs n false D := by
    intro m bs hsz
    iintro Hm Hb Hv1 Hv2 #Hok Hid
    imod ghostVar_update_halves (some (i, durSt m bs) : CState) γk _ _ $$ Hv1 Hv2 with ⟨Hv1, Hv2⟩
    icases csStartRes_split (L := L) (some (i, durSt m bs))
      (fun i' x e => by cases e; exact ⟨rfl, Nat.le_refl _⟩) $$ [Hm Hb] with ⟨Hi, Ht⟩
    · dsimp only [csStartRes, durSt]; iframe Hm; iexact Hb
    imodintro
    unfold dbKeepF
    iexists γk, some (i, durSt m bs)
    iframe Hv1 Hi Hok
    isplitr
    · ipureintro; exact htie _
    iframe Hv2 Ht Hid
    ipureintro
    show (durSt m bs).Wf
    simp only [CSt.Wf, durSt, List.length_map]
    exact ⟨hsz.symm, Nat.le_refl _, Nat.zero_le _, trivial⟩
  unfold bbolt.fileHoldsMDurCI
  icases Hf with (Hf | ⟨%hD0, Hf⟩)
  · unfold bbolt.fileHoldsMDurC
    icases Hf with ⟨%m, %bs, Hm, Hb, %hm, #Hrc⟩
    obtain ⟨hmaps, hsz, hlo, hhi, hpos, hcut, hxs, himg, hlen⟩ := hm
    iapply hsplit m bs hsz $$ Hm Hb Hv1 Hv2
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
  · icases (bbolt.fileInitC_iff (hG := ⟨G, L⟩) i).1 $$ Hf with ⟨%m, %bs, Hm, Hb, %hI⟩
    obtain ⟨-, hsz, hlo, hhi⟩ := bbolt.initImgC_size hI
    iapply hsplit m bs hsz $$ Hm Hb Hv1 Hv2
    · unfold dbStOk
      imodintro
      iintro %f %hc
      have := durSt_crashed hlo hhi hc
      have hvm : (durSt m bs).vmeta = m := by simp [CSt.vmeta, durSt]
      unfold dbGoodI; ileft; ipureintro; rw [this, hvm]; exact hI
    unfold dbIdle; iexists m, bs; isplitr; · ipureintro; rfl
    ileft; ipureintro; exact ⟨hI, hD0⟩

/-- **The `db` row's file, lent** (at `blank = false`): no file (the row's data `∅`, the row kept), or the file
`i` the state names, as the crash-mode `Open` takes it (`fileHoldsMDurCI` at the row's data), with a wand putting it
back. -/
theorem dbKeepF_lendFile (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino)
    (hs : NamesH) (n : Nat) (D : bbolt.Data) :
    dbKeepF (L := L) js hs n false D ⊢ ∃ s : CState, ⌜dbTie js hs n s⌝ ∗
      ((⌜s = none ∧ D = ∅⌝ ∗ dbKeepF (L := L) js hs n false D) ∨
       ∃ i, ⌜sIno s = some i⌝ ∗ bbolt.fileHoldsMDurCI (hG := ⟨G, L⟩) i D ∗
         (bbolt.fileHoldsMDurCI (hG := ⟨G, L⟩) i D ==∗ dbKeepF (L := L) js hs n false D)) := by
  iintro H
  iunfold dbKeepF at H
  icases H with ⟨%γk, %s, Hv1, Hi, #Hok, %htie, Hv2, Ht, %hwf, Hid⟩
  iexists s
  isplitr; · ipureintro; exact htie
  rcases s with _ | ⟨i, x⟩
  · ileft
    unfold dbIdle
    icases Hid with %hD
    isplitr; · ipureintro; exact ⟨rfl, hD⟩
    iunfold dbKeepF
    iexists γk, none
    iframe Hv1 Hi Hok Hv2 Ht
    isplitr; · ipureintro; exact htie
    isplitr; · ipureintro; exact hwf
    unfold dbIdle; ipureintro; exact hD
  iright; iexists i; isplitr; · ipureintro; rfl
  have htie' : ∀ x' : CSt, dbTie js hs n (some (i, x')) := fun x' K hK j hj => htie K hK j hj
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
  icases Hid with (⟨%hI, %hD⟩ | ⟨%hm, Hrc, %hD⟩)
  · isplitl [Hm Hb]
    · unfold bbolt.fileHoldsMDurCI; iright
      isplitr; · ipureintro; exact hD
      iapply (bbolt.fileInitC_iff (hG := ⟨G, L⟩) i).2
      iexists m, bs; iframe Hm Hb; ipureintro; exact hI
    iintro Hf
    iapply dbKeepF_ofFile L js hs n D γk _ i htie' (.inl hD) $$ Hv1 Hv2 Hf
  · obtain ⟨hmaps, hsz, hlo, hhi, himg, hlen⟩ := hm
    rcases hD with ⟨hpos, hcut, hxs, hD⟩ | hbl
    rotate_left
    · cases hbl
    isplitl [Hm Hb Hrc]
    · unfold bbolt.fileHoldsMDurCI; ileft
      unfold bbolt.fileHoldsMDurC
      iexists m, bs; iframe Hm Hb Hrc
      ipureintro; exact ⟨hmaps, hsz, hlo, hhi, hpos, hcut, hxs, himg, hlen⟩
    iintro Hf
    iapply dbKeepF_ofFile L js hs n D γk _ i htie' hD $$ Hv1 Hv2 Hf

/-- The open's data: the row's at a file, `∅` otherwise (`openFileC`'s). -/
def openD0 (hs : NamesH) (Dd : bbolt.Data) : bbolt.Data :=
  match hs.cur !! go!"db" with
  | some (.file _) => Dd
  | _ => ∅

/-- **The `db` row's file for the crash-mode open** (at `blank = false`): with every write of `db` below a committed
`n0`, a crash keeping the entries below `max n n0` finds `db` as it is (`HistCoh`), so the row's state names the file
`hs` names (`dbTie`); the row lends it as `openFileC` at its data (`openD0`), with a wand taking it back. -/
theorem dbKeepF_lendOpen (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino)
    (hs : NamesH) (n n0 : Nat) (Dd : bbolt.Data) (hcoh : HistCoh hs js (.except []))
    (hwb : dbWritesBelow js hs n0) :
    ⊢ dbKeepF (L := L) js hs n false Dd ==∗
      bbolt.openFileC (hG := ⟨G, L⟩) hs go!"db" (openD0 hs Dd) ∗
      (bbolt.openFileC (hG := ⟨G, L⟩) hs go!"db" (openD0 hs Dd) ==∗ dbKeepF (L := L) js hs n false Dd) := by
  iintro Hdb
  have hcur : ∀ i, hs.cur !! go!"db" = some (.file i) → ∀ s : CState, dbTie js hs n s → sIno s = some i := by
    intro i hi s htie
    refine htie (fun y => y < max n n0) (fun y e E _ hy => Nat.lt_of_lt_of_le hy (Nat.le_max_left n n0)) i ?_
    rw [valAfter_congr_writes hs js (fun y => y < max n n0) (fun _ => True) go!"db"
      (fun xe hxe hw => ⟨fun _ => trivial, fun _ => Nat.lt_of_lt_of_le (hwb xe hxe hw) (Nat.le_max_right n n0)⟩),
      hcoh.2 _ (fun _ _ => trivial) _ (by simp [NameSet.Mem]), hi]
  icases dbKeepF_lendFile L js hs n Dd $$ Hdb with ⟨%s, %htie, (⟨%hs0, Hdb⟩ | ⟨%i, %hsi, Hf, Hback⟩)⟩
  · -- no file in the row: `hs` names none
    have hnf : ∀ i, hs.cur !! go!"db" ≠ some (.file i) := fun i hi => by
      have := hcur i hi s htie; rw [hs0.1] at this; cases this
    imodintro
    unfold bbolt.openFileC openD0
    rcases hc : hs.cur !! go!"db" with _ | ⟨i | J⟩
    · isplitr; · ipureintro; rfl
      iintro -; imodintro; iexact Hdb
    · exact absurd hc (hnf _)
    · isplitr; · ipureintro; rfl
      iintro -; imodintro; iexact Hdb
  · unfold bbolt.openFileC openD0
    rcases hc : hs.cur !! go!"db" with _ | ⟨i' | J⟩
    · imod Hback $$ Hf with Hdb
      imodintro; isplitr; · ipureintro; rfl
      iintro -; imodintro; iexact Hdb
    · have := hcur i' hc s htie
      rw [hsi] at this; cases this
      imodintro; iframe Hf; iexact Hback
    · imod Hback $$ Hf with Hdb
      imodintro; isplitr; · ipureintro; rfl
      iintro -; imodintro; iexact Hdb

/-- **The row's data is a pre-image** at `blank = false` (`dbIdle`'s non-blank disjunct: `∅` or `Meta` alone). -/
theorem dbKeepF_preImage (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino)
    (hs : NamesH) (n : Nat) (D : bbolt.Data) :
    dbKeepF (L := L) js hs n false D ⊢ dbKeepF (L := L) js hs n false D ∗ ⌜bkImage.bkPreImage D⌝ := by
  iintro H
  iunfold dbKeepF at H
  icases H with ⟨%γk, %s, Hv1, Hi, #Hok, %htie, Hv2, Ht, %hwf, Hid⟩
  have key : ∀ s : CState, dbIdle (L := L) false D s ⊢ dbIdle (L := L) false D s ∗ ⌜bkImage.bkPreImage D⌝ := by
    intro s
    rcases s with _ | ⟨i, x⟩
    · unfold dbIdle
      iintro %hD; isplitr; · ipureintro; exact hD
      ipureintro; exact Or.inl hD
    · unfold dbIdle
      iintro ⟨%m, %bs, %hx, Hc⟩
      icases Hc with (%hc | ⟨%hc, #Hr, %hc2⟩)
      · isplitr
        · iexists m, bs; isplitr; · ipureintro; exact hx
          ileft; ipureintro; exact hc
        ipureintro; exact Or.inl hc.2
      · have hD : bkImage.bkPreImage D := by
          rcases hc2 with hc2 | hc2
          · exact hc2.2.2.2
          · cases hc2
        isplitr
        · iexists m, bs; isplitr; · ipureintro; exact hx
          iright; iframe Hr; isplitr; · ipureintro; exact hc
          ipureintro; exact hc2
        ipureintro; exact hD
  icases key s $$ Hid with ⟨Hid, %hD⟩
  isplitl
  · iunfold dbKeepF
    iexists γk, s
    iframe Hv1 Hi Hok Hv2 Ht Hid
    ipureintro; exact ⟨htie, hwf⟩
  ipureintro; exact hD

end dbfile

section openau
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem srvKeepN_sub_openMask (p : GoString) :
    (↑srvKeepN : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs p)) \ ↑osN) \ ↑osShN := by
  have h0 : (↑srvKeepN : CoPset) ## ↑(dbNs p) := by
    unfold srvKeepN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑srvKeepN : CoPset) ## ↑Fs.osN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑srvKeepN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩

/-- The open's claim, as `crOutH` names it, and `db` absent when the open created it. -/
theorem crOut_claim (js : Ino) (hs : NamesH) (dq : DFrac) (oc : Option (Nat × Nat × Ino)) :
    crOut (GF := GF) js (.except []) go!"db" hs dq oc ⊢
      osNames js (.except []) dq (crOutH js hs oc) ∗
        ⌜∀ x s i, oc = some (x, s, i) → hs.cur !! go!"db" = none⌝ := by
  rcases oc with _ | ⟨x, s, i⟩
  · simp only [crOut, crOutH]
    iintro H; iframe H; ipureintro; intro _ _ _ h; cases h
  · simp only [crOut, crOutH]
    iintro ⟨%hc, -, H⟩; iframe H; ipureintro; intro _ _ _ _; exact hc.1

/-- (hNS H7, step 10) **Code's WAL row state refutes `blank = true`**: the row lent (its arm needs `blank = false`), or
held at a state with no named WAL (`walNoSaveF0I`'s `blank = true` arm needs it named). -/
theorem walNoSaveR_notBlank (h : WalH GF) (γw : GName) (st : WalRowSt)
    (hst : ∀ i o, st = .own i o → ∀ d, o = some d → d.named = false) :
    ⊢ ▷ walNoSaveR h true false γw -∗ ghostVar γw (1 : Qp).half st -∗ ◇ False := by
  iintro Hrow Hw
  iunfold walNoSaveR at Hrow
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  icases Hrow with ⟨-, Hrow⟩
  ihave Hrow := later_or.1 $$ Hrow
  icases Hrow with (Hown | Hlent)
  · imod later_exists_except0 $$ Hown with ⟨%i1, Hown⟩
    imod later_exists_except0 $$ Hown with ⟨%o1, Hown⟩
    icases Hown with ⟨Hf, >Hw1⟩
    icases ghostVar_agree _ _ _ _ _ $$ Hw1 Hw with %Heq
    have ho := hst i1 o1 Heq.symm
    iunfold walNoSaveF0I at Hf
    icases Hf with ⟨-, -, -, Harm⟩
    ihave Harm := later_or.1 $$ Harm
    icases Harm with (>%ha | Harm)
    · exact absurd ha.2 (by decide)
    ihave Harm := later_or.1 $$ Harm
    icases Harm with (Harm | >%ha)
    · icases Harm with ⟨>%ha, -⟩
      obtain ⟨hs, -, hn⟩ := ha
      obtain ⟨d, rfl⟩ := Option.isSome_iff_exists.1 hs
      have h1 := hn d rfl
      rw [ho d rfl] at h1
      cases h1
    · exact absurd ha (by decide)
  · icases Hlent with ⟨>%hb, -⟩
    exact absurd hb (by decide)

/-- Step 10's `Qc`: code's resources at the open's commit (the phase half, `γdr` at the outcome's claim, `γk` shot at
the open's inode, `γw` as it was). -/
def bootFirstKOpenQc (γph : GName) (kp : SrvKN GF) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js : Ino)
    (hs : NamesH) (Dd : bbolt.Data) (st : WalRowSt) (x : Option (Nat × Nat × Ino) × Ino) : IProp GF :=
  iprop(srvKeepPh γph (1 : Qp).half (.first false false false) ∗
    ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, crOutH js hs x.1)) : DataSub), Dd) ∗
    dghostVar kp.γk DFrac.discard (some x.2) ∗ ghostVar kp.γw (1 : Qp).half st)

/-- (hNS H7, step 10, plan §2 row 10; G1, §10.2) **The crash-mode open's update, from the slot**: before the
backend's move, code's phase half, its half of `γdr` at `(jd, cd, some (jm, cm, some (js, hs)), Dd)`, `γc` pending, its
half of `γk`, the open's crashed-side token `token kp.γo`, `£ 2`, its WAL row state (refuting `blank = true`) and the
payload at the open's data `KB D0 D0` (`D0 := openD0 hs Dd`) give `newFileM`'s `osAUnc` at `r := ½` of `(js, .except
[])` at `hs`: each opening opens the slot, lends the row's half of the claim and the row's file (`dbKeepF_lendOpen`;
code's `hcoh`, `hwb` and `osCommitLb n0` tie the row's state to `hs`'s `db`), and an abort puts them back. The commit
closes the row at `dbOpenF` (the open's record and token, the credits, `γc`, the law `srvOpenLeftLaw`), at the bound
`max n n0` with the outcome's claim (`crOutH`), and gives code `bootFirstKOpenQc`. -/
theorem bootFirstK_openAU [ne : FsNoErrAll] (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF)
    (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (jd jm js : Ino) (cd cm : DirCl) (hs : NamesH) (Dd : bbolt.Data) (n0 : Nat) (st : WalRowSt)
    (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (P : BParams)
    (W Pk : BNames → IProp GF) (path : GoString)
    (hcoh : HistCoh hs js (.except [])) (hwb : dbWritesBelow js hs n0)
    (hst : ∀ i o, st = .own i o → ∀ d, o = some d → d.named = false) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      osCommitLb n0 -∗ srvOpenLeftLaw KB kp.γc -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) -∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
      dghostVar kp.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗ token kp.γo -∗ token kp.γoq -∗ £ 2 -∗
      ghostVar kp.γw (1 : Qp).half st -∗ KB (openD0 hs Dd) (openD0 hs Dd) -∗
      osAUnc (L := hG.goose_localGS)
        iprop(osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗
          bbolt.openFileC hs go!"db" (openD0 hs Dd) ∗ KB (openD0 hs Dd) (openD0 hs Dd))
        (fun x : Option (Nat × Nat × Ino) × Ino => iprop(⌜crIno go!"db" hs x.1 x.2⌝ ∗
          bkRecAt x.2 (openD0 hs Dd) KB IC Out gic gout kp.γo kp.γoq P W Pk ∗
          crOut js (.except []) go!"db" hs (DFrac.own (1 : Qp).half) x.1))
        (bootFirstKOpenQc γph kp jd cd jm cm js hs Dd st)
        ((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑osN) \ ↑osShN) := by
  iintro #Hinv #Hn0 Hlaw Hph Hx0 Hc Hk Htok Htq Hlc Hw HKB
  iapply osAUnc_coiter _ _ _
    (iprop(srvKeepPh γph (1 : Qp).half (.first false false false) ∗
      ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) ∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗
      dghostVar kp.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ token kp.γo ∗ token kp.γoq ∗ £ 2 ∗
      ghostVar kp.γw (1 : Qp).half st ∗ KB (openD0 hs Dd) (openD0 hs Dd) ∗ srvOpenLeftLaw KB kp.γc))
    ((((⊤ : CoPset) \ ↑(dbNs path)) \ ↑osN) \ ↑osShN) $$ [] [Hph Hx0 Hc Hk Htok Htq Hlc Hw HKB Hlaw]
  rotate_left
  · iframe Hph Hx0 Hc Hk Htok Htq Hlc Hw HKB Hlaw
  iintro !> ⟨Hph, Hx0, Hc, Hk, Htok, Htq, Hlc, Hw, HKB, Hlaw⟩
  unfold osAUncPre
  iintro Hnc
  imod srvKeepFirst_accF γ id dd γd Kb Kbc kr γph γt kp (hkr kp (srvKPayEq_refl kp)) _ (srvKeepN_sub_openMask path)
    $$ Hinv Hph Hnc with ⟨Hnc, Hph, %h, %blank, %hh, Hrow, Hdk, Hcl⟩
  -- the row's file-system instance is the program's (`HasExt`'s `sem_eq`)
  have hamb := (‹HasExt fsExt›).sem_eq
  obtain ⟨⟨ext, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩ := h
  have hS := hamb.symm.trans has.sem_eq
  clear hamb
  subst hS
  let hL : WalH GF := ⟨⟨_, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩
  cases blank
  rotate_left
  · imod walNoSaveR_notBlank hL kp.γw st hst $$ Hrow Hw with %hf
    exact hf.elim
  iunfold dataKeepF at Hdk
  imod later_exists_except0 $$ Hdk with ⟨%jd', Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%cd', Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%ms, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%n, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%Dd', Hdk⟩
  icases Hdk with ⟨>%hp, Hcd, Hms, >#Hn, >Hdr, Hdb⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hx0 Hdr with %heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  rw [dataSubRow_false]
  simp only [dataSubClaims, dataDbRow]
  icases Hms with ⟨Hcm, >Hsr⟩
  ihave Hdb := later_or.1 $$ Hdb
  icases Hdb with (Hdb | Hop)
  rotate_left
  · icases Hop with ⟨-, Hop⟩
    iunfold dbOpenF at Hop
    imod later_exists_except0 $$ Hop with ⟨%i0, Hop⟩
    imod later_exists_except0 $$ Hop with ⟨%D, Hop⟩
    imod later_exists_except0 $$ Hop with ⟨%KB', Hop⟩
    icases Hop with ⟨-, -, -, -, >Hc', -⟩
    iexfalso
    ihave %Hv := dghostVar_valid_2 kp.γc (none : Option SrvOpenKeyT) (DFrac.own 1) none (DFrac.own 1) $$ Hc Hc'
    exact absurd Hv.1 (dfrac_own_one_op_invalid _)
  icases Hdb with ⟨>%hok, >Hdb, >Hkr⟩
  imod dbKeepF_lendOpen (G := hG.goose_globalGS) hG.goose_localGS js hs n n0 Dd hcoh hwb $$ Hdb
    with ⟨Hfile, Hback⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  iframe Hsr Hfile HKB Hnc
  isplit
  · -- abort: the row's claim and file back, the slot closed as it was
    iintro ⟨Hsr, Hfile, HKB⟩
    imod Hclose with -
    imod Hback $$ Hfile with Hdb
    imod Hcl $$ %false Hrow [Hcd Hcm Hsr Hdr Hdb Hkr] with -
    · inext
      iunfold dataKeepF
      iexists jd, cd, some (jm, cm, some (js, hs)), n, Dd
      rw [dataSubRow_false]
      simp only [dataSubClaims, dataDbRow]
      iframe Hcd Hcm Hsr Hn Hdr
      isplitr
      · ipureintro; exact hp
      ileft
      iframe Hdb Hkr
      ipureintro; exact hok
    imodintro
    iframe Hph Hx0 Hc Hk Htok Htq Hlc Hw HKB Hlaw
  · -- commit: the row at `dbOpenF` with the outcome's claim, at the bound `max n n0`
    iintro %x ⟨%hcr, #Hrec, Hout⟩
    imod Hclose with -
    icases crOut_claim js hs _ x.1 $$ Hout with ⟨Hsr, %hnone⟩
    imod dghostVar_update_halves (some x.2) kp.γk none none $$ Hkr Hk with ⟨Hks, -⟩
    imod dghostVar_persist kp.γk _ (some x.2) $$ Hks with #Hks
    imod ghostVar_update_halves ((jd, cd, (some (jm, cm, some (js, crOutH js hs x.1)) : DataSub), Dd)) kp.γdr _ _
      $$ Hx0 Hdr with ⟨Hx0, Hdr⟩
    icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨Hl1, Hl2⟩
    have hwb' : dbWritesBelow js hs (max n n0) := fun xe hxe hw =>
      Nat.lt_of_lt_of_le (hwb xe hxe hw) (Nat.le_max_right n n0)
    have hpend := crOutH_pend js hs (max n n0) x.1 x.2 hcoh hwb' hcr hnone
    imod Hcl $$ %false Hrow [Hcd Hcm Hsr Hdr Hl1 Hl2 Hc Htok Htq Hlaw Hn] with -
    · inext
      iunfold dataKeepF
      iexists jd, cd, some (jm, cm, some (js, crOutH js hs x.1)), max n n0, Dd
      rw [dataSubRow_false]
      simp only [dataSubClaims, dataDbRow]
      iframe Hcd Hcm Hsr Hdr
      isplitr
      · ipureintro
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, dataLeftH_blankOff jd cd _ n (max n n0) false
          (Nat.le_max_left n n0) (dataLeftH_crOut jd cd jm cm js hs n false x.1 hp.2.2.2.2)⟩
      isplitr
      · rcases Nat.le_total n n0 with hle | hle
        · rw [Nat.max_eq_right hle]; iexact Hn0
        · rw [Nat.max_eq_left hle]; iexact Hn
      iright
      isplitr
      · ipureintro; first | rfl | trivial
      iunfold dbOpenF
      iexists x.2, openD0 hs Dd, KB
      iframe Hl1 Hl2 Hc Hlaw
      isplitr
      · ipureintro; exact ⟨⟨_, backend.theFs_eq GF⟩, hpend⟩
      iunfold bkRecTok
      iexists IC, Out, gic, gout, P, W, Pk
      iframe Hrec Htok Htq
    imodintro
    unfold bootFirstKOpenQc
    iframe Hph Hx0 Hks Hw

/-- (hNS H7, step 10) **Before the open: the row's data is a pre-image** (`bootstrapBackend`'s `⌜bkPreImage D0⌝`, and the
payload `KB D0 D0` from `srvPreImgLaw`): a slot open with code's `γdr` half at `Dd`, its WAL row state (refuting
`blank = true`) and `γc` pending (refuting `dbOpenF`) reads `dbIdle`'s non-blank disjunct, and closes the slot
unchanged. -/
theorem bootFirstK_peekPre (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF)
    (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k) (E : CoPset) (hE : ↑srvKeepN ⊆ E)
    (jd jm js : Ino) (cd cm : DirCl) (hs : NamesH) (Dd : bbolt.Data) (st : WalRowSt)
    (hst : ∀ i o, st = .own i o → ∀ d, o = some d → d.named = false) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) -∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
      ghostVar kp.γw (1 : Qp).half st ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ srvKeepPh γph (1 : Qp).half (.first false false false) ∗
      ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) ∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗ ghostVar kp.γw (1 : Qp).half st ∗
      ⌜bkImage.bkPreImage Dd⌝ := by
  iintro #Hinv Hnc Hph Hx0 Hc Hw
  imod srvKeepFirst_accF γ id dd γd Kb Kbc kr γph γt kp (hkr kp (srvKPayEq_refl kp)) E hE
    $$ Hinv Hph Hnc with ⟨Hnc, Hph, %h, %blank, %hh, Hrow, Hdk, Hcl⟩
  have hamb := (‹HasExt fsExt›).sem_eq
  obtain ⟨⟨ext, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩ := h
  have hS := hamb.symm.trans has.sem_eq
  clear hamb
  subst hS
  let hL : WalH GF := ⟨⟨_, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩
  cases blank
  rotate_left
  · imod walNoSaveR_notBlank hL kp.γw st hst $$ Hrow Hw with %hf
    exact hf.elim
  iunfold dataKeepF at Hdk
  imod later_exists_except0 $$ Hdk with ⟨%jd', Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%cd', Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%ms, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%n, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%Dd', Hdk⟩
  icases Hdk with ⟨>%hp, Hcd, Hms, >#Hn, >Hdr, Hdb⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hx0 Hdr with %heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  rw [dataSubRow_false]
  simp only [dataSubClaims, dataDbRow]
  icases Hms with ⟨Hcm, >Hsr⟩
  ihave Hdb := later_or.1 $$ Hdb
  icases Hdb with (Hdb | Hop)
  rotate_left
  · icases Hop with ⟨-, Hop⟩
    iunfold dbOpenF at Hop
    imod later_exists_except0 $$ Hop with ⟨%i0, Hop⟩
    imod later_exists_except0 $$ Hop with ⟨%D, Hop⟩
    imod later_exists_except0 $$ Hop with ⟨%KB', Hop⟩
    icases Hop with ⟨-, -, -, -, >Hc', -⟩
    iexfalso
    ihave %Hv := dghostVar_valid_2 kp.γc (none : Option SrvOpenKeyT) (DFrac.own 1) none (DFrac.own 1) $$ Hc Hc'
    exact absurd Hv.1 (dfrac_own_one_op_invalid _)
  icases Hdb with ⟨>%hok, >Hdb, >Hkr⟩
  icases dbKeepF_preImage hG.goose_localGS js hs n Dd $$ Hdb with ⟨Hdb, %hpre⟩
  imod Hcl $$ %false Hrow [Hcd Hcm Hsr Hdr Hdb Hkr Hn] with -
  · inext
    iunfold dataKeepF
    iexists jd, cd, some (jm, cm, some (js, hs)), n, Dd
    rw [dataSubRow_false]
    simp only [dataSubClaims, dataDbRow]
    iframe Hcd Hcm Hsr Hn Hdr
    isplitr
    · ipureintro; exact hp
    ileft
    iframe Hdb Hkr
    ipureintro; exact hok
  imodintro
  iframe Hnc Hph Hx0 Hc Hw
  ipureintro; exact hpre

/-- Step 10's `Qo`: after the open, its outcome `y.1` at the inode `y.2`, the commit's `Qc` (at the commit's outcome, at
the same inode), code's half of the claim after the outcome (`newFileM`'s closing wand's
inputs, kept for the flip). -/
def bootFirstKOpenQo (γph : GName) (kp : SrvKN GF) (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js : Ino)
    (hs : NamesH) (Dd : bbolt.Data) (st : WalRowSt) (y : Option (Nat × Nat × Ino) × Ino) : IProp GF :=
  iprop(∃ x : Option (Nat × Nat × Ino) × Ino, ⌜crIno go!"db" hs y.1 y.2 ∧ x.2 = y.2⌝ ∗
    bootFirstKOpenQc γph kp jd cd jm cm js hs Dd st x ∗
    crOut js (.except []) go!"db" hs (DFrac.own (1 : Qp).half) y.1)

/-- (hNS H7, step 10) **The crash-mode open's file input** (`bootstrapBackend`'s `Fx -∗ ∀ P W Pk, newFileM …`): from
`Exist`'s claim (`existHalfPre` on code's half of `js`'s claim at `hs`) and `bootFirstK_openAU`'s inputs, `newFileM` at
the open's data `openD0 hs Dd`: `qo := some ½` (code's half), `r := ½` (the slot's, in the update), the directory side
`nameDirF` from `Exist`'s claim, the mode's laws, and the update `bootFirstK_openAU`; the closing wand packs
`bootFirstKOpenQo`. -/
theorem bootFirstK_newFileM [ne : FsNoErrAll] (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF)
    (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (jd jm js : Ino) (cd cm : DirCl) (hs : NamesH) (Dd : bbolt.Data) (n0 : Nat) (st : WalRowSt)
    (KB : Data → Data → IProp GF) (hKB : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout : GName) (path : GoString) (noFsync : Bool) (hnf : noFsync = false)
    (hpath : ∃ d0, path = child d0 go!"db")
    (hcoh : HistCoh hs js (.except [])) (hwb : dbWritesBelow js hs n0)
    (hst : ∀ i o, st = .own i o → ∀ d, o = some d → d.named = false) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
        hG.goose_localGS -∗
      osCommitLb n0 -∗ srvOpenLeftLaw KB kp.γc -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗
      ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) -∗
      dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
      dghostVar kp.γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗ token kp.γo -∗ token kp.γoq -∗ £ 2 -∗
      ghostVar kp.γw (1 : Qp).half st -∗ KB (openD0 hs Dd) (openD0 hs Dd) -∗
      kbStepI KB IC -∗ kbSyncI KB Out -∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) -∗
      savedPredOwn gout DFrac.discard Out -∗
      bootstrapBackend.existHalfPre path (.except []) js (1 : Qp).half hs -∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM path noFsync (openD0 hs Dd) (bootFirstKOpenQc γph kp jd cd jm cm js hs Dd st)
          (bootFirstKOpenQo γph kp jd cd jm cm js hs Dd st) P W Pk
          (.crash KB IC Out gic gout kp.γo kp.γoq rfl hKB) := by
  iintro #Hinv #Hn0 Hlaw Hph Hx0 Hc Hk Htok Htq Hlc Hw HKB Hstep Hsync Hsv Hso Hfx %P %W %Pk
  simp only [newFileM, bootstrapBackend.existHalfPre, onFs_eq]
  isplitr
  · ipureintro; exact hnf
  isplitr [Hstep Hsync Hsv Hso]
  rotate_left
  · iframe Hstep Hsync Hsv Hso
  icases Hfx with ⟨%R, %d, %b, %dq, %qc, ⟨%hp, %hb, %hN, %hfit, %hnd⟩, #Hos, #Hsi, Hpath, Hperm, Hn⟩
  obtain ⟨d0, hd0⟩ := hpath
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hp.symm.trans hd0)
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  iexists js, go!"db", NameSet.except [], hs, some (1 : Qp).half, (1 : Qp).half
  isplitr
  · ipureintro; exact ⟨hN, Qp.half_add_half 1, hnd⟩
  isplitl [Hpath Hperm]
  · iunfold nameDirF
    iexists R, d, dq, qc
    iframe Hos Hsi Hpath Hperm
    ipureintro; exact ⟨hp, hb, hfit⟩
  isplitl [Hn]
  · iexact Hn
  isplitl [Hlaw Hph Hx0 Hc Hk Htok Htq Hlc Hw HKB]
  · iapply bootFirstK_openAU γ id dd γd Kb Kbc kr γph γt kp hkr jd jm js cd cm hs Dd n0 st KB IC Out gic gout P W Pk
      path hcoh hwb hst $$ Hinv Hn0 Hlaw Hph Hx0 Hc Hk Htok Htq Hlc Hw HKB
  iintro %x %oc %hcr HQc Hout
  unfold bootFirstKOpenQo
  iexists x
  iframe HQc Hout
  ipureintro; exact ⟨hcr, rfl⟩

/-- (hNS H7, step 10, plan §2 row 10; G1, G3) **`bootstrapBackend(cfg, false)` on a crash-mode first start**: with
code's half of the snapshot directory's claim at `hs` given to `Exist` and the open (`existHalfPre`, on `js`), its
half of `γdr` naming `hs` and the row's data `Dd`, its WAL row state (refuting `blank = true`), `γc` pending, its half of
`γk`, the open's crashed-side token, `£ 2`, the payload's initial resource `Ki` with `srvPreImgLaw`, `srvOpenLeftLaw`
and the mode's laws, and every write of `db` in `hs` below a committed `n0`: a slot open first reads the row's data as
a pre-image (`bootFirstK_peekPre`), so `D0 := openD0 hs Dd` (`Dd` at a file, `∅` otherwise) takes the payload `KB D0 D0`;
`Exist` (`existHalf.law`) answers `false` only on an absent `db` (`D0 = ∅`, so `xb := True`); the file input is
`bootFirstK_newFileM`. The post is `bootstrapBackend.spec`'s first arm, at `Qo := bootFirstKOpenQo`. -/
theorem bootFirstK_step10 [ne : FsNoErrAll] [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (hBB : bootstrapBackend.spec (GF := GF) (hG := hG))
    (hEx : bootstrapBackend.existHalf.law (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (Lk : TLink GF)
    (Ir : BNames → IProp GF)
    (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (γph γt : GName) (kp : SrvKN GF)
    (hkr : ∀ k, srvKPayEq k kp → ∀ ph, kr ph k)
    (jd jm js : Ino) (cd cm : DirCl) (hs : NamesH) (Dd : bbolt.Data) (n0 : Nat) (st : WalRowSt)
    (KB : Data → Data → IProp GF) (hKB : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) (gic gout : GName) (Ki : IProp GF)
    (hlen : cfg.DataDir'.length < 2 ^ 60) (hcfg : bootCfgOk cfg) (hN : N + 7 + bootWB ≤ wbInit)
    (hdo : storage.dbOpensOk) (hnf : cfg.UnsafeNoFsync' = false)
    (hpath : ∃ d0, config.backendPathOf cfg.DataDir' = child d0 go!"db")
    (hcoh : HistCoh hs js (.except [])) (hwb : dbWritesBelow js hs n0)
    (hst : ∀ i o, st = .own i o → ∀ d, o = some d → d.named = false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗ Lk.B ∗ (∀ γB : BNames, Ir γB) ∗
        □ (∀ i0 : Fs.Ino, bootIcLaw cl (bootP (storage.openLimit cfg))
          ((BModeF.crash KB IC Out gic gout kp.γo kp.γoq rfl hKB : BModeF HasLC.hasLC GF).at i0)) ∗
        srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt
          hG.goose_localGS ∗
        osCommitLb n0 ∗ srvOpenLeftLaw KB kp.γc ∗ srvPreImgLaw KB Ki ∗ Ki ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗
        ghostVar kp.γdr (1 : Qp).half (jd, cd, (some (jm, cm, some (js, hs)) : DataSub), Dd) ∗
        dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗
        dghostVar kp.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ token kp.γo ∗ token kp.γoq ∗ £ 2 ∗
        ghostVar kp.γw (1 : Qp).half st ∗
        kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out ∗
        bootstrapBackend.existHalfPre (config.backendPathOf cfg.DataDir') (.except []) js (1 : Qp).half hs }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : Data) (i0 : Fs.Ino),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D ∧ (bk.beExist' = false → openD0 hs Dd = ∅)⌝ ∗
          bootBackendRows cfg bk γA cil d cl (Lk := Lk)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB))) cfg.UnsafeNoFsync'
              (bootFirstKOpenQo γph kp jd cd jm cm js hs Dd st) i0
              (BModeF.crash KB IC Out gic gout kp.γo kp.γoq rfl hKB)) ∗
          bootBackendNewM cl N γA d D ((BModeF.crash KB IC Out gic gout kp.γo kp.γoq rfl hKB : BModeF HasLC.hasLC GF).at i0).tagOf
            (Ir := Ir) ∗ wbTok d.γB }} := by
  have hExist : false = false →
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
          bootstrapBackend.existHalfPre (config.backendPathOf cfg.DataDir') (.except []) js (1 : Qp).half hs }}
        (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b;
          bootstrapBackend.existHalfPre (config.backendPathOf cfg.DataDir') (.except []) js (1 : Qp).half hs ∗
          ⌜(b = false → openD0 hs Dd = ∅) ∧ (b = true → True)⌝ }} := by
    intro _
    iintro %Φ' Hpre HΦ'
    wp_apply (hEx (config.backendPathOf cfg.DataDir') (.except []) js (1 : Qp).half hs) $$ Hpre as %x ⟨Hfx, %hx⟩
    iapply HΦ'
    iframe Hfx
    ipureintro
    refine ⟨fun hf => ?_, fun _ => trivial⟩
    obtain ⟨d0, hd0⟩ := hpath
    have h0 := hx hf d0 go!"db" hd0 (by unfold NameOk; decide)
    unfold openD0
    rw [h0]
  iintro %Φ ⟨#Hpkg, Hz, Hfg, %hver, Htp, HLk, HIr, #Hic, #Hinv, #Hn0, Hlaw, Hpre, Hki, Hph, Hx0, Hc, Hk, Htok, Htq, Hlc,
    Hw, Hstep, Hsync, Hsv, Hso, Hfx⟩ HΦ
  iapply (wp_ncfupd _ _ (by rfl))
  iintro Hnc
  imod bootFirstK_peekPre γ id dd γd Kb Kbc kr γph γt kp hkr _ CoPset.subseteq_top jd jm js cd cm hs Dd st hst
    $$ Hinv Hnc Hph Hx0 Hc Hw with ⟨Hnc, Hph, Hx0, Hc, Hw, %hpre⟩
  have hpreD0 : bkImage.bkPreImage (openD0 hs Dd) := by
    unfold openD0
    split
    · exact hpre
    · exact Or.inl rfl
  iunfold srvPreImgLaw at Hpre
  icases Hpre with #Hpre
  ihave HKB := Hpre $$ %(openD0 hs Dd) %hpreD0 Hki
  imodintro
  iframe Hnc
  wp_apply (bootstrapBackend.spec_T hBB cfg false none N cl Lk Ir false (fun _ _ => iprop(True))
      (bootstrapBackend.existHalfPre (config.backendPathOf cfg.DataDir') (.except []) js (1 : Qp).half hs)
      (BModeF.crash KB IC Out gic gout kp.γo kp.γoq rfl hKB) (openD0 hs Dd)
      (bootFirstKOpenQc γph kp jd cd jm cm js hs Dd st) (bootFirstKOpenQo γph kp jd cd jm cm js hs Dd st)
      (bootFirstKOpenQo γph kp jd cd jm cm js hs Dd st) True
      hlen hcfg hN hdo bootQMono_true hExist)
    $$ [Hz Hfg Htp HLk HIr Hfx Hlaw Hph Hx0 Hc Hk Htok Htq Hlc Hw HKB Hstep Hsync Hsv Hso] as %bkl %err Hpost
  · iframe Hz Hfg Htp HLk HIr
    isplitr
    · ipureintro; exact hver
    dsimp only
    isplitr
    · ipureintro; exact hpreD0
    iframe Hfx
    isplitl
    · iintro Hfx
      rw [hnf]
      iapply bootFirstK_newFileM γ id dd γd Kb Kbc kr γph γt kp hkr jd jm js cd cm hs Dd n0 st KB hKB IC Out gic gout
        (config.backendPathOf cfg.DataDir') false rfl hpath hcoh hwb hst
        $$ Hinv Hn0 Hlaw Hph Hx0 Hc Hk Htok Htq Hlc Hw HKB Hstep Hsync Hsv Hso Hfx
    isplitr
    · iexact Hic
    isplitr
    · iintro %_; itrivial
    -- (#92 item 8) no synced frame here: the trivial sync law, the frame `bootQoS _ Qo Qo = Qo`
    iapply bootSyncLaw_self
  iapply HΦ
  icases Hpost with (%he | Hok)
  · ileft; ipureintro; exact he
  isimp only [bootQoS_self] at Hok
  iright; iexact Hok

end openau

end EtcdGrove
end Perennial
