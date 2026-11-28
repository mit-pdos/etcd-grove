/-
`pkg/wait`'s `*list` (`wait.go`): its own invariant, the shared vocabulary of the specs of
`list.Register`, `list.Trigger`, `list.IsRegistered` and the proof of `New`. Lean-first (no Rocq
counterpart); the contract `New` establishes from them is `isWait` (`wait/Defs.lean`).

**The shards.** A `list` holds a slice `e` of 64 `listElement`s (written once, by `New`), each a
`sync.RWMutex` `l` over a map `m` (`id ↦ chan any`; the field itself written once, by `New`, so
read-only outside the lock). The `k`-th shard has two ghost maps, named in the wait's ghost map
`γw` (`k ↪[γw]□ (γs, γr)`, persistent: what pins a reader's and a writer's view of the shard to
the same names). A shard's lock invariant (fractional, as Perennial's `RWMutex` needs) is a
`q`-fraction of the map and `q/2` of the ghost map authority `γs` mirroring it (`waitShardP`); the
other half of the authority, with the resources of each live id, is the shard's invariant
(`waitShardInv`): the id's element of `γs`, its channel's handoff (`isHandoff γh ch (waitVal γh Ψ)
True True`) with the producer's token, the registration condition `□ R id Ψ`, and its element of
`γr`. A writer (`Register`, `Trigger`), holding the lock (the whole authority half), opens the
invariant for a ghost step that moves the resources in or out.

**The registrations** (`γr`, the request path's unit 4d): every id ever registered in the shard,
to its channel's consumer token's name and its registration's flag's `g`; the invariant holds,
for each, the id's slot (`idSlot γi id`, kept forever: so a caller of `Register(id)` holding the
slot finds `id` nowhere, and the `log.Panicf("dup id")` branch is unreachable) and its flag by the
live map (`waitRegStateO`): exclusive while the id is live, discarded once a `Trigger` took it out
(`waitShard_take`). So a reader who sees `id` absent from the live map and knows it registered
gets the discarded flag (`waitShard_gone`): the registration is gone (`waitGone`).

**The reader** (`waitListReader`): one reader slot (`sync.ownRWMutex`) of each shard's lock, with
the shard's names and invariant, for `IsRegistered`.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.wait.Defs
public import GeneratedProof.go_etcd_io.etcd.pkg.v3.wait
public import Perennial.Golang.Theory.Map
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.GhostMap
public import Perennial.IrisLib.BI

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

def waitShardN : Namespace := nroot .@ "wait_shard"

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The address of shard `i` (`&w.e[i]`) of the slice `sl`. -/
abbrev waitShardAddr (sl : GoSlice) (i : Nat) : Loc :=
  sliceIndexRef wait.listElement (i : Int) sl

/-- The address of a shard's lock. -/
abbrev waitShardLock (ea : Loc) : Loc := structFieldRef wait.listElement go!"l" ea

/-- The address of a shard's map field. -/
abbrev waitShardMap (ea : Loc) : Loc := structFieldRef wait.listElement go!"m" ea

end addrs

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A shard's lock invariant** `P q`: a `q`-fraction of its map `mref`'s contents `M`, and
`q/2` of the ghost map `γs` mirroring them. -/
def waitShardP (mref : Loc) (γs : GName) (q : Qp) : IProp GF :=
  iprop(∃ M : GMap w64 Loc, ownMap mref (DFrac.own q) M ∗ ghostMapAuth γs q.half M)

instance waitShardP_fractional (mref : Loc) (γs : GName) :
    Fractional (waitShardP (GF := GF) mref γs) where
  fractional q1 q2 := by
    have hm := fun (M : GMap w64 Loc) => (ownMap_fractional (GF := GF) mref M).fractional q1 q2
    have hg := fun M => (ghostMapAuth_fractional (GF := GF) (K := w64) (V := Loc) γs M).fractional
      q1.half q2.half
    unfold waitShardP
    refine ⟨?_, ?_⟩
    · iintro ⟨%M, Hm, Hg⟩
      rw [Qp_half_add]
      icases (hm M).1 $$ Hm with ⟨Hm1, Hm2⟩
      icases (hg M).1 $$ Hg with ⟨Hg1, Hg2⟩
      isplitl [Hm1 Hg1]
      · iexists M; iframe
      · iexists M; iframe
    · iintro ⟨⟨%M1, Hm1, Hg1⟩, ⟨%M2, Hm2, Hg2⟩⟩
      ihave %Heq := ghostMapAuth_agree γs _ _ M1 M2 $$ Hg1 Hg2
      subst Heq
      iexists M1
      rw [Qp_half_add]
      isplitl [Hm1 Hm2]
      · iapply (hm M1).2; iframe
      · iapply (hg M1).2; iframe

/-- **A registered id's resources**, in its shard's invariant (live map's part), its
registration's flag `g`: the channel `ch`'s handoff (for the value `Ψ'` the registration's
receiver expects), its producer's token (nothing sent yet), the registration condition's
expectation `Ψ` (`□ R id Ψ`), the registration's record (keyed by `g`: the id, the channel's
consumer token's name, whether final, the escrow's name), and how `Ψ'` is made of `Ψ` once the
flag is discarded (etcd#21401 follow-up 4: a non-final registration's receiver gets the discarded
flag too). -/
def waitEntry (γr : GName) (R : w64 → (GoInterface → IProp GF) → IProp GF) (id : w64)
    (ch : Loc) (g : GName) : IProp GF :=
  iprop(∃ (γh : HandoffNames) (Ψ Ψ' : GoInterface → IProp GF) (fin : Bool) (e : GName),
    isHandoff (V := GoInterface) γh ch (waitVal γh Ψ') iprop(True) iprop(False) ∗
    handoffProducer γh false ∗ □ R id Ψ ∗ g ↪[γr]□ ((id, γh.takenName, fin, e) : WaitRec) ∗
    □ (∀ x, Ψ x -∗ dghostVar g DFrac.discard () -∗ Ψ' x))

/-- **A registration's state** (its record `v` keyed by its flag `g`), by the live flags `Lg`
(the flag of each live id's registration): live, its flag exclusive and its id's slot; gone, its
flag discarded and, final, the slot (kept forever), or, not final, the slot until its escrow
takes it back (then the escrow token, given in). -/
def waitRecState (γi : IdNames) (Lg : GMap w64 GName) (g : GName) (v : WaitRec) : IProp GF :=
  if Lg !! v.1 = some g then iprop(dghostVar g (DFrac.own 1) () ∗ idSlot γi v.1)
  else iprop(dghostVar g DFrac.discard () ∗
    (if v.2.2.1 then idSlot γi v.1 else iprop(idSlot γi v.1 ∨ dghostVar v.2.2.2 (DFrac.own 1) ())))

/-- The registrations' part of a shard's invariant (`G`: every registration ever made in the
shard, by its flag), each's state by the live flags `Lg`. -/
def waitRegs (γi : IdNames) (Lg : GMap w64 GName) (G : GMap GName WaitRec) : IProp GF :=
  iprop([∗map] g ↦ v ∈ G, waitRecState γi Lg g v)

/-- **A shard's invariant** (ghost maps `γs`, the live registrations mirroring the Go map, and
`γr`, every registration ever made in the shard): the other half of `γs`'s authority, the live
ids' flags `Lg` (of the live map's domain), each live id's element and resources, `γr`'s
authority and each registration's state. -/
def waitShardInv (γi : IdNames) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (γs γr : GName) : IProp GF :=
  iprop(∃ (M : GMap w64 Loc) (Lg : GMap w64 GName) (G : GMap GName WaitRec),
    ghostMapAuth γs (1 : Qp).half M ∗ ⌜∀ id, (M !! id).isSome = (Lg !! id).isSome⌝ ∗
    ([∗map] id ↦ ch ∈ M, id ↪[γs] ch ∗ ∃ g, ⌜Lg !! id = some g⌝ ∗ waitEntry γr R id ch g) ∗
    ghostMapAuth γr 1 G ∗ waitRegs γi Lg G)

/-- **Shard `ea`, the `k`-th** (persistent): its names in the wait's ghost map `γw`, its map
field, its lock's writer guard, its invariant. -/
def waitShard (γi : IdNames) (γw : GName) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (ea : Loc) (k : w64) : IProp GF :=
  iprop(∃ (mref : Loc) (γs γr : GName), k ↪[γw]□ (γs, γr) ∗ waitShardMap ea ↦□ mref ∗
    sync.isRWMutexGuard (waitShardLock ea) (waitShardP mref γs) ∗
    inv waitShardN (waitShardInv γi R γs γr))

instance waitShard_persistent (γi : IdNames) (γw : GName)
    (R : w64 → (GoInterface → IProp GF) → IProp GF) (ea : Loc) (k : w64) :
    Persistent (waitShard (GF := GF) γi γw R ea k) := by
  unfold waitShard; infer_instance

/-- **The `*list` `l`** (persistent): its 64 shards. -/
def waitList (l : Loc) (γi : IdNames) (γw : GName)
    (R : w64 → (GoInterface → IProp GF) → IProp GF) : IProp GF :=
  iprop(∃ sl : GoSlice, structFieldRef wait.list' go!"e" l ↦□ sl ∗ ⌜sint.Z sl.len = 64⌝ ∗
    □ (∀ i : Nat, ⌜i < 64⌝ -∗ waitShard γi γw R (waitShardAddr sl i) (W64 i)))

instance waitList_persistent (l : Loc) (γi : IdNames) (γw : GName)
    (R : w64 → (GoInterface → IProp GF) → IProp GF) : Persistent (waitList (GF := GF) l γi γw R) := by
  unfold waitList; infer_instance

/-- A reader slot of shard `ea`'s lock, the `k`-th, with the shard's names and invariant. -/
def waitShardReader (γi : IdNames) (γw : GName) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (ea : Loc) (k : w64) : IProp GF :=
  iprop(∃ (mref : Loc) (γs γr : GName), k ↪[γw]□ (γs, γr) ∗ waitShardMap ea ↦□ mref ∗
    sync.ownRWMutex (waitShardLock ea) (waitShardP mref γs) ∗
    inv waitShardN (waitShardInv γi R γs γr))

/-- **The reader's resource** of the `*list` `l`: a reader slot of each shard's lock. -/
def waitListReader (l : Loc) (γi : IdNames) (γw : GName)
    (R : w64 → (GoInterface → IProp GF) → IProp GF) : IProp GF :=
  iprop(∃ sl : GoSlice, structFieldRef wait.list' go!"e" l ↦□ sl ∗ ⌜sint.Z sl.len = 64⌝ ∗
    [∗list] i ↦ _u ∈ List.replicate 64 (), waitShardReader γi γw R (waitShardAddr sl i) (W64 i))

/-! ## Ghost steps -/

theorem waitAuth_halves (γs : GName) (M : GMap w64 Loc) :
    ghostMapAuth (GF := GF) γs 1 M ⊣⊢
      ghostMapAuth γs (1 : Qp).half M ∗ ghostMapAuth γs (1 : Qp).half M := by
  have h := (ghostMapAuth_fractional (GF := GF) (K := w64) (V := Loc) γs M).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- Two slots of the same id: impossible. -/
theorem waitSlot_absurd (γi : IdNames) (id : w64) :
    ⊢ idSlot (GF := GF) γi id -∗ idSlot γi id -∗ False := by
  iintro Hs Hs'
  iunfold idSlot at Hs Hs'
  ihave %Hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Hs Hs'
  exfalso
  exact absurd (DFrac.valid_op_own Hv.1) (by simp)

/-- An exclusive flag and any other share of it: impossible. -/
theorem waitFlag_absurd (g : GName) (dq : DFrac) :
    ⊢ dghostVar (GF := GF) g dq () -∗ dghostVar g (DFrac.own 1) () -∗ False := by
  iintro H1 H2
  ihave %Hv := dghostVar_valid_2 g () dq () (DFrac.own 1) $$ H1 H2
  exfalso
  exact absurd (DFrac.valid_op_own Hv.1) (by simp)

theorem waitRecState_live (γi : IdNames) (Lg : GMap w64 GName) (g : GName) (v : WaitRec)
    (h : Lg !! v.1 = some g) :
    waitRecState (GF := GF) γi Lg g v = iprop(dghostVar g (DFrac.own 1) () ∗ idSlot γi v.1) := by
  unfold waitRecState; rw [if_pos h]

theorem waitRecState_gone (γi : IdNames) (Lg : GMap w64 GName) (g : GName) (v : WaitRec)
    (h : Lg !! v.1 ≠ some g) :
    waitRecState (GF := GF) γi Lg g v = iprop(dghostVar g DFrac.discard () ∗
      (if v.2.2.1 then idSlot γi v.1 else
        iprop(idSlot γi v.1 ∨ dghostVar v.2.2.2 (DFrac.own 1) ()))) := by
  unfold waitRecState; rw [if_neg h]

/-- A registration's state depends only on whether its flag is its id's live flag. -/
theorem waitRecState_congr (γi : IdNames) (Lg Lg' : GMap w64 GName) (g : GName) (v : WaitRec)
    (h : (Lg' !! v.1 = some g) ↔ (Lg !! v.1 = some g)) :
    waitRecState (GF := GF) γi Lg g v = waitRecState γi Lg' g v := by
  by_cases hl : Lg !! v.1 = some g
  · rw [waitRecState_live γi Lg g v hl, waitRecState_live γi Lg' g v (h.2 hl)]
  · rw [waitRecState_gone γi Lg g v hl, waitRecState_gone γi Lg' g v (fun h' => hl (h.1 h'))]

theorem waitRegs_congr (γi : IdNames) (Lg Lg' : GMap w64 GName) (G : GMap GName WaitRec)
    (h : ∀ g v, G !! g = some v → ((Lg' !! v.1 = some g) ↔ (Lg !! v.1 = some g))) :
    ([∗map] g ↦ v ∈ G, waitRecState (GF := GF) γi Lg g v) ⊢
      [∗map] g ↦ v ∈ G, waitRecState γi Lg' g v := by
  refine BigSepM.bigSepM_mono (fun {k v} hk => ?_)
  rw [waitRecState_congr γi Lg Lg' k v (h k v (by simpa [gmap_get?_eq] using hk))]

/-- A registration's state holds a share of its flag. -/
theorem waitRecState_flag (γi : IdNames) (Lg : GMap w64 GName) (g : GName) (v : WaitRec) :
    waitRecState (GF := GF) γi Lg g v ⊢ ∃ dq, dghostVar g dq () := by
  by_cases hl : Lg !! v.1 = some g
  · rw [waitRecState_live γi Lg g v hl]
    iintro ⟨Hf, -⟩; iexists _; iexact Hf
  · rw [waitRecState_gone γi Lg g v hl]
    iintro ⟨Hf, -⟩; iexists _; iexact Hf

/-- A flag held exclusively names no registration yet. -/
theorem waitRegs_fresh (γi : IdNames) (Lg : GMap w64 GName) (G : GMap GName WaitRec) (g : GName) :
    ⊢ ([∗map] g ↦ v ∈ G, waitRecState (GF := GF) γi Lg g v) -∗ dghostVar g (DFrac.own 1) () -∗
      ⌜G !! g = none⌝ := by
  iintro Hregs Hf
  cases hG : G !! g with
  | none => ipureintro; rfl
  | some v =>
    icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
      (Φ := fun g v => waitRecState (GF := GF) γi Lg g v) (m := G) hG).1 $$ Hregs with ⟨Hst, -⟩
    ihave ⟨%dq, Hf'⟩ := waitRecState_flag γi Lg g v $$ Hst
    iexfalso
    iapply waitFlag_absurd g dq $$ Hf' Hf

/-- What `Trigger(id, nil)` brings (etcd#21401 follow-up 4), if anything: a registration of `id`
(by its flag `g`) that is final, or whose escrow token the caller holds. -/
def waitNilPre (γr : GName) (id : w64) : Option (GName × WaitRec) → IProp GF
  | none => iprop(True)
  | some (g, v) => iprop(g ↪[γr]□ v ∗ ⌜v.1 = id⌝ ∗
      (if v.2.2.1 then iprop(True) else dghostVar v.2.2.2 (DFrac.own 1) ()))

/-- Taking `id`'s entry (if any) out of its shard, the writer holding the lock's half: its
registration's flag is discarded (gone), and the slot stays with the registration. A
registration of `id` the caller brings (final, or with its escrow token: `waitNilPre`) is the
live one. -/
theorem waitShard_take (γi : IdNames) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (γs γr : GName) (id : w64) (M : GMap w64 Loc) (o : Option (GName × WaitRec)) :
    ⊢ inv waitShardN (waitShardInv γi R γs γr) -∗ £ 1 -∗ ghostMapAuth γs (1 : Qp).half M -∗
      waitNilPre γr id o ={⊤}=∗
      ghostMapAuth γs (1 : Qp).half (GMap.delete id M) ∗
      (match M !! id with
       | some ch => ∃ g, waitEntry γr R id ch g ∗ dghostVar g DFrac.discard () ∗
           ⌜∀ p, o = some p → p.1 = g⌝
       | none => iprop(True)) := by
  iintro #Hinv Hlc Hg Hpre
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑waitShardN) $$ Hlc Hi with Hi
  iunfold waitShardInv at Hi
  icases Hi with ⟨%M', %Lg, %G, Hg', %HLg, Hm, Hgr, Hregs⟩
  ihave %Heq := ghostMapAuth_agree γs _ _ M M' $$ Hg Hg'
  subst Heq
  cases h : M !! id with
  | none =>
    have hd : GMap.delete id M = M := by
      ext k; by_cases e : id = k
      · subst e; simp [GMap.lookup_delete_iff, h]
      · simp [GMap.lookup_delete_iff, e]
    rw [hd]
    imod Hclose $$ [Hg' Hm Hgr Hregs] with -
    · inext; iunfold waitShardInv; iexists M, Lg, G; iframe; ipureintro; exact HLg
    imodintro; iframe
  | some ch =>
    icases (BigSepM.bigSepM_delete (PROP := IProp GF)
      (Φ := fun id ch => iprop(id ↪[γs] ch ∗ ∃ g, ⌜Lg !! id = some g⌝ ∗ waitEntry γr R id ch g))
      (m := M) h).1 $$ Hm with ⟨⟨Hel, %g, %HLgid, Hent⟩, Hm⟩
    iunfold waitEntry at Hent
    icases Hent with ⟨%γh, %Ψ, %Ψ', %fin, %e, #Hh, Hp, #HR, #Hr, #HΨ⟩
    ihave %HG := ghost_map_lookup $$ Hgr Hr
    iunfold waitRegs at Hregs
    icases (BigSepM.bigSepM_delete (PROP := IProp GF)
      (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi Lg g v) (m := G) HG).1 $$ Hregs
      with ⟨Hst, Hregs⟩
    rw [waitRecState_live γi Lg g _ HLgid]
    icases Hst with ⟨Hfl, Hs⟩
    -- the registration the caller brings is the live one
    ihave ⟨Hgr, Hregs, Hs, %Hpg⟩ : iprop(ghostMapAuth γr 1 G ∗
        ([∗map] k ↦ v ∈ GMap.delete g G, waitRecState (GF := GF) γi Lg k v) ∗ idSlot γi id ∗
        ⌜∀ p, o = some p → p.1 = g⌝) $$ [Hpre Hregs Hs Hgr]
    · cases o with
      | none => iframe; ipureintro; intro p hp; cases hp
      | some p =>
        obtain ⟨g', v'⟩ := p
        iunfold waitNilPre at Hpre
        icases Hpre with ⟨#Hr', %Hv', Hesc⟩
        by_cases hgg : g' = g
        · iframe; ipureintro; intro p hp; cases hp; exact hgg
        ihave %HG' := ghost_map_lookup $$ Hgr Hr'
        have HG'' : (GMap.delete g G) !! g' = some v' := by
          rw [GMap.lookup_delete_ne G (Ne.symm hgg)]; exact HG'
        icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
          (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi Lg g v) (m := GMap.delete g G)
          HG'').1 $$ Hregs with ⟨Hst', -⟩
        have hnl : Lg !! v'.1 ≠ some g' := by
          rw [Hv', HLgid]; intro hc; cases hc; exact hgg rfl
        rw [waitRecState_gone γi Lg g' v' hnl]
        icases Hst' with ⟨-, Hst'⟩
        iexfalso
        cases hf : v'.2.2.1
        · simp only [hf, Bool.false_eq_true, ↓reduceIte]
          icases Hst' with (Hs' | He')
          · rw [Hv']; iapply waitSlot_absurd γi id $$ Hs Hs'
          · iapply waitFlag_absurd v'.2.2.2 _ $$ He' Hesc
        · simp only [hf, ↓reduceIte]
          rw [Hv']; iapply waitSlot_absurd γi id $$ Hs Hst'
    imod dghostVar_persist $$ Hfl with #Hfl
    ihave Hga := (waitAuth_halves γs M).2 $$ [Hg Hg']
    · iframe
    imod ghost_map_delete $$ Hga Hel with Hga
    icases (waitAuth_halves γs _).1 $$ Hga with ⟨Hg, Hg'⟩
    have hLg' : ∀ g'' (v'' : WaitRec), (GMap.delete g G) !! g'' = some v'' →
        (((GMap.delete id Lg) !! v''.1 = some g'') ↔ (Lg !! v''.1 = some g'')) := by
      intro g'' v'' hv
      have hne : g ≠ g'' := by intro e; subst e; simp at hv
      by_cases hid : v''.1 = id
      · rw [hid, GMap.lookup_delete, HLgid]
        constructor
        · intro hc; cases hc
        · intro hc; cases hc; exact absurd rfl hne
      · rw [GMap.lookup_delete_ne Lg (Ne.symm hid)]
    imod Hclose $$ [Hg' Hm Hgr Hregs Hs] with -
    · inext; iunfold waitShardInv; iexists _, GMap.delete id Lg, G; iframe Hg' Hgr
      isplitr
      · ipureintro; intro k
        by_cases e : id = k
        · subst e; simp [GMap.lookup_delete_iff]
        · rw [GMap.lookup_delete_ne M e, GMap.lookup_delete_ne Lg e]; exact HLg k
      isplitl [Hm]
      · iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
          (Φ := fun id' ch => iprop(id' ↪[γs] ch ∗ ∃ g, ⌜Lg !! id' = some g⌝ ∗
            waitEntry γr R id' ch g))
          (Ψ := fun id' ch => iprop(id' ↪[γs] ch ∗ ∃ g, ⌜(GMap.delete id Lg) !! id' = some g⌝ ∗
            waitEntry γr R id' ch g)) (m := GMap.delete id M) (fun {k v} hk => by
            have hne : id ≠ k := by
              intro e; subst e; simp [gmap_get?_eq] at hk
            rw [GMap.lookup_delete_ne Lg hne])) $$ Hm
      iunfold waitRegs
      iapply (BigSepM.bigSepM_delete (PROP := IProp GF)
        (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi (GMap.delete id Lg) g v) (m := G)
        HG).2
      isplitl [Hs]
      · have hnl : (GMap.delete id Lg) !! ((id, γh.takenName, fin, e) : WaitRec).1 ≠ some g := by
          simp [GMap.lookup_delete_iff]
        rw [waitRecState_gone γi _ g _ hnl]
        iframe Hfl
        cases fin
        · simp only [Bool.false_eq_true, ↓reduceIte]; ileft; iexact Hs
        · simp only [↓reduceIte]; iexact Hs
      iapply (waitRegs_congr γi Lg (GMap.delete id Lg) (GMap.delete g G) hLg')
      iexact Hregs
    imodintro
    iframe Hg
    iexists g
    isplitl [Hp]
    · iunfold waitEntry
      iexists γh, Ψ, Ψ', fin, e
      iframe Hp
      iframe #
    isplitr
    · iexact Hfl
    ipureintro; exact Hpg

/-- An id live in its shard holds its slot in its registration: a second slot is impossible
(`Register`'s `log.Panicf("dup id")`). -/
theorem waitShard_dup (γi : IdNames) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (γs γr : GName) (id : w64) (M : GMap w64 Loc) (ch : Loc) (h : M !! id = some ch) :
    ⊢ inv waitShardN (waitShardInv γi R γs γr) -∗ £ 1 -∗ ghostMapAuth γs (1 : Qp).half M -∗
      idSlot γi id ={⊤}=∗ False := by
  iintro #Hinv Hlc Hg Hs
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑waitShardN) $$ Hlc Hi with Hi
  iunfold waitShardInv at Hi
  icases Hi with ⟨%M', %Lg, %G, Hg', %HLg, Hm, Hgr, Hregs⟩
  ihave %Heq := ghostMapAuth_agree γs _ _ M M' $$ Hg Hg'
  subst Heq
  icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
    (Φ := fun id ch => iprop(id ↪[γs] ch ∗ ∃ g, ⌜Lg !! id = some g⌝ ∗ waitEntry γr R id ch g))
    (m := M) h).1 $$ Hm with ⟨⟨-, %g, %HLgid, Hent⟩, -⟩
  iunfold waitEntry at Hent
  icases Hent with ⟨%γh, %Ψ, %Ψ', %fin, %e, -, -, -, #Hr, -⟩
  ihave %HG := ghost_map_lookup $$ Hgr Hr
  iunfold waitRegs at Hregs
  icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
    (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi Lg g v) (m := G) HG).1 $$ Hregs
    with ⟨Hst, -⟩
  rw [waitRecState_live γi Lg g _ HLgid]
  icases Hst with ⟨-, Hs'⟩
  iexfalso
  iapply waitSlot_absurd γi id $$ Hs Hs'

/-- **A gone final registration is not live** (linkv-txn stage B1, 2026-10-20; `waitShard_gone`'s
converse): an id whose final registration's flag is discarded is not in the live map (that
registration keeps the slot, which a live one holds too). -/
theorem waitShard_gone_absent (γi : IdNames) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (γs γr : GName) (id : w64) (M : GMap w64 Loc) (t g e : GName) :
    ⊢ inv waitShardN (waitShardInv γi R γs γr) -∗ £ 1 -∗ ghostMapAuth γs (1 : Qp).half M -∗
      g ↪[γr]□ ((id, t, true, e) : WaitRec) -∗ dghostVar g DFrac.discard () ={⊤}=∗
      ghostMapAuth γs (1 : Qp).half M ∗ ⌜M !! id = none⌝ := by
  iintro #Hinv Hlc Hg #Hr #Hd
  cases h : M !! id with
  | none => iframe Hg; imodintro; ipureintro; rfl
  | some ch =>
    iinv Hinv with Hi Hclose
    imod lc_fupd_elim_later (E := ⊤ \ ↑waitShardN) $$ Hlc Hi with Hi
    iunfold waitShardInv at Hi
    icases Hi with ⟨%M', %Lg, %G, Hg', %HLg, Hm, Hgr, Hregs⟩
    ihave %Heq := ghostMapAuth_agree γs _ _ M M' $$ Hg Hg'
    subst Heq
    icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
      (Φ := fun id ch => iprop(id ↪[γs] ch ∗ ∃ g, ⌜Lg !! id = some g⌝ ∗ waitEntry γr R id ch g))
      (m := M) h).1 $$ Hm with ⟨⟨-, %gl, %HLgid, Hent⟩, -⟩
    iunfold waitEntry at Hent
    icases Hent with ⟨%γh, %Ψ, %Ψ', %fin, %e', -, -, -, #Hrl, -⟩
    ihave %HG := ghost_map_lookup $$ Hgr Hr
    ihave %HGl := ghost_map_lookup $$ Hgr Hrl
    iunfold waitRegs at Hregs
    iexfalso
    by_cases hgg : g = gl
    · subst hgg
      icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
        (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi Lg g v) (m := G) HG).1 $$ Hregs
        with ⟨Hst, -⟩
      rw [waitRecState_live γi Lg g _ HLgid]
      icases Hst with ⟨Hf, -⟩
      iapply waitFlag_absurd g _ $$ Hd Hf
    · icases (BigSepM.bigSepM_delete (PROP := IProp GF)
        (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi Lg g v) (m := G) HGl).1 $$ Hregs
        with ⟨Hstl, Hregs⟩
      have HG' : (GMap.delete gl G) !! g = some ((id, t, true, e) : WaitRec) := by
        rw [GMap.lookup_delete_ne G (Ne.symm hgg)]; exact HG
      icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
        (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi Lg g v) (m := GMap.delete gl G)
        HG').1 $$ Hregs with ⟨Hst, -⟩
      rw [waitRecState_live γi Lg gl _ HLgid]
      have hnl : Lg !! ((id, t, true, e) : WaitRec).1 ≠ some g := by
        show Lg !! id ≠ some g
        rw [HLgid]; intro hc; cases hc; exact hgg rfl
      rw [waitRecState_gone γi Lg g _ hnl]
      icases Hstl with ⟨-, Hs1⟩
      icases Hst with ⟨-, Hs2⟩
      simp only [↓reduceIte]
      iapply waitSlot_absurd γi id $$ Hs1 Hs2

/-- **Registering** `id` (not live in its shard; its slot) with the channel `ch`'s handoff, under
the flag `g` (exclusive, fresh): the id's live entry and its registration's record. -/
theorem waitShard_register (γi : IdNames) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (γs γr : GName) (id : w64) (M : GMap w64 Loc) (ch : Loc) (h : M !! id = none)
    (γh : HandoffNames) (Ψ Ψ' : GoInterface → IProp GF) (fin : Bool) (e g : GName) :
    ⊢ inv waitShardN (waitShardInv γi R γs γr) -∗ £ 1 -∗ ghostMapAuth γs (1 : Qp).half M -∗
      idSlot γi id -∗
      isHandoff (V := GoInterface) γh ch (waitVal γh Ψ') iprop(True) iprop(False) -∗
      handoffProducer γh false -∗ □ R id Ψ -∗ dghostVar g (DFrac.own 1) () -∗
      □ (∀ x, Ψ x -∗ dghostVar g DFrac.discard () -∗ Ψ' x) ={⊤}=∗
      ghostMapAuth γs (1 : Qp).half (<[id := ch]> M) ∗
        g ↪[γr]□ ((id, γh.takenName, fin, e) : WaitRec) := by
  iintro #Hinv Hlc Hg Hs #Hh Hp #HR Hflag #HΨ
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑waitShardN) $$ Hlc Hi with Hi
  iunfold waitShardInv at Hi
  icases Hi with ⟨%M', %Lg, %G, Hg', %HLg, Hm, Hgr, Hregs⟩
  ihave %Heq := ghostMapAuth_agree γs _ _ M M' $$ Hg Hg'
  subst Heq
  iunfold waitRegs at Hregs
  ihave %HGg := waitRegs_fresh γi Lg G g $$ Hregs Hflag
  have hLgn : Lg !! id = none := by
    have := HLg id; rw [h] at this
    cases hl : Lg !! id with
    | none => rfl
    | some _ => rw [hl] at this; cases this
  imod ghost_map_insert_persist g ((id, γh.takenName, fin, e) : WaitRec) HGg $$ Hgr with ⟨Hgr, #Hr⟩
  ihave Hga := (waitAuth_halves γs M).2 $$ [Hg Hg']
  · iframe
  imod ghost_map_insert id ch h $$ Hga with ⟨Hga, Hel⟩
  icases (waitAuth_halves γs _).1 $$ Hga with ⟨Hg, Hg'⟩
  have hLg' : ∀ g'' (v'' : WaitRec), G !! g'' = some v'' →
      (((<[id := g]> Lg) !! v''.1 = some g'') ↔ (Lg !! v''.1 = some g'')) := by
    intro g'' v'' hv
    have hne : g ≠ g'' := by intro e; subst e; rw [HGg] at hv; cases hv
    by_cases hid : v''.1 = id
    · rw [hid, GMap.lookup_insert, hLgn]
      constructor
      · intro hc; cases hc; exact absurd rfl hne
      · intro hc; cases hc
    · rw [GMap.lookup_insert_ne Lg g (Ne.symm hid)]
  imod Hclose $$ [Hg' Hm Hgr Hregs Hel Hp Hs Hflag] with -
  · inext; iunfold waitShardInv; iexists _, <[id := g]> Lg, _; iframe Hg' Hgr
    isplitr
    · ipureintro; intro k
      by_cases e : id = k
      · subst e; simp [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne M ch e, GMap.lookup_insert_ne Lg g e]; exact HLg k
    isplitl [Hm Hel Hp]
    · iapply (BigSepM.bigSepM_insert (PROP := IProp GF)
        (Φ := fun id' ch => iprop(id' ↪[γs] ch ∗ ∃ g', ⌜(<[id := g]> Lg) !! id' = some g'⌝ ∗
          waitEntry γr R id' ch g')) (m := M) (x := ch) h).2
      iframe Hel
      isplitl [Hp]
      · iexists g
        isplitr
        · ipureintro; exact GMap.lookup_insert Lg id g
        iunfold waitEntry
        iexists γh, Ψ, Ψ', fin, e
        iframe Hp
        iframe #
      iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
          (Φ := fun id' ch => iprop(id' ↪[γs] ch ∗ ∃ g', ⌜Lg !! id' = some g'⌝ ∗
            waitEntry γr R id' ch g'))
          (Ψ := fun id' ch => iprop(id' ↪[γs] ch ∗ ∃ g', ⌜(<[id := g]> Lg) !! id' = some g'⌝ ∗
            waitEntry γr R id' ch g')) (m := M) (fun {k v} hk => by
            have hne : id ≠ k := by
              intro e; subst e; simp [gmap_get?_eq, h] at hk
            rw [GMap.lookup_insert_ne Lg g hne])) $$ Hm
    iunfold waitRegs
    iapply (BigSepM.bigSepM_insert (PROP := IProp GF)
      (Φ := fun g' (v : WaitRec) => waitRecState (GF := GF) γi (<[id := g]> Lg) g' v) (m := G)
      (x := ((id, γh.takenName, fin, e) : WaitRec)) HGg).2
    isplitl [Hs Hflag]
    · rw [waitRecState_live γi _ g _ (GMap.lookup_insert Lg id g)]
      iframe Hs Hflag
    iapply (waitRegs_congr γi Lg (<[id := g]> Lg) G hLg')
    iexact Hregs
  imodintro
  iframe Hg Hr

/-- **A registration not live is gone**: `id` not in the live map `M` (as a reader sees it, any
fraction of `γs`'s authority) has every registration's flag discarded. -/
theorem waitShard_gone (γi : IdNames) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (γs γr : GName) (id : w64) (M : GMap w64 Loc) (q : Qp) (g : GName) (v : WaitRec)
    (hv : v.1 = id) (h : M !! id = none) :
    ⊢ inv waitShardN (waitShardInv γi R γs γr) -∗ £ 1 -∗ ghostMapAuth γs q M -∗
      g ↪[γr]□ v ={⊤}=∗ ghostMapAuth γs q M ∗ dghostVar g DFrac.discard () := by
  iintro #Hinv Hlc Hg #Hr
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑waitShardN) $$ Hlc Hi with Hi
  iunfold waitShardInv at Hi
  icases Hi with ⟨%M', %Lg, %G, Hg', %HLg, Hm, Hgr, Hregs⟩
  ihave %Heq := ghostMapAuth_agree γs _ _ M M' $$ Hg Hg'
  subst Heq
  ihave %HG := ghost_map_lookup $$ Hgr Hr
  iunfold waitRegs at Hregs
  icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
    (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi Lg g v) (m := G) HG).1 $$ Hregs
    with ⟨Hst, Hregs⟩
  have hnl : Lg !! v.1 ≠ some g := by
    have := HLg id; rw [h] at this; rw [hv]
    intro hc; rw [hc] at this; cases this
  rw [waitRecState_gone γi Lg g v hnl]
  icases Hst with ⟨#Hd, Hrest⟩
  imod Hclose $$ [Hg' Hm Hgr Hregs Hrest] with -
  · inext; iunfold waitShardInv; iexists M, Lg, G; iframe Hg' Hm Hgr
    isplitr
    · ipureintro; exact HLg
    iunfold waitRegs
    iapply Hregs
    iframe Hd Hrest
  imodintro
  iframe Hg Hd

/-- **A gone non-final registration's escrow gives the slot back** (etcd#21401 follow-up 4): its
flag discarded and its escrow token held, the registration still has the slot (its token was not
given in), which it gives for the token. -/
theorem waitShard_reclaim (γi : IdNames) (R : w64 → (GoInterface → IProp GF) → IProp GF)
    (γs γr : GName) (id : w64) (t g e : GName) :
    ⊢ inv waitShardN (waitShardInv γi R γs γr) -∗ £ 1 -∗
      g ↪[γr]□ ((id, t, false, e) : WaitRec) -∗ dghostVar g DFrac.discard () -∗
      dghostVar e (DFrac.own 1) () ={⊤}=∗ idSlot γi id := by
  iintro #Hinv Hlc #Hr #Hd He
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑waitShardN) $$ Hlc Hi with Hi
  iunfold waitShardInv at Hi
  icases Hi with ⟨%M, %Lg, %G, Hg', %HLg, Hm, Hgr, Hregs⟩
  ihave %HG := ghost_map_lookup $$ Hgr Hr
  iunfold waitRegs at Hregs
  icases (BigSepM.bigSepM_delete (PROP := IProp GF)
    (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi Lg g v) (m := G) HG).1 $$ Hregs
    with ⟨Hst, Hregs⟩
  by_cases hl : Lg !! ((id, t, false, e) : WaitRec).1 = some g
  · rw [waitRecState_live γi Lg g _ hl]
    icases Hst with ⟨Hf, -⟩
    iexfalso
    iapply waitFlag_absurd g _ $$ Hd Hf
  rw [waitRecState_gone γi Lg g _ hl]
  icases Hst with ⟨#Hd', Hst⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hst with (Hs | He')
  rotate_left
  · iexfalso
    iapply waitFlag_absurd e _ $$ He' He
  imod Hclose $$ [Hg' Hm Hgr Hregs He] with -
  · inext; iunfold waitShardInv; iexists M, Lg, G; iframe Hg' Hm Hgr
    isplitr
    · ipureintro; exact HLg
    iunfold waitRegs
    iapply (BigSepM.bigSepM_delete (PROP := IProp GF)
      (Φ := fun g (v : WaitRec) => waitRecState (GF := GF) γi Lg g v) (m := G) HG).2
    iframe Hregs
    rw [waitRecState_gone γi Lg g _ hl]
    iframe Hd'
    simp only [Bool.false_eq_true, ↓reduceIte]
    iright; iexact He
  imodintro
  iexact Hs

/-- **The reclaim law** (etcd#21401 follow-up 4) over the `*list`: a gone non-final
registration's escrow gives the id's slot back, at the id's shard. -/
theorem waitList_reclaim (l : Loc) (γi : IdNames) (γw : GName)
    (R : w64 → (GoInterface → IProp GF) → IProp GF) (id : w64) (t g : GName) :
    ⊢ waitList l γi γw R -∗ waitEsc γw id t g -∗ dghostVar g DFrac.discard () -∗ £ 1 ={⊤}=∗
      idSlot γi id := by
  iintro #Hl Hesc #Hd Hlc
  iunfold waitList at Hl
  icases Hl with ⟨%sl, -, -, #Hsh⟩
  have hn64 : (uint.Z (id % W64 64)).toNat < 64 := by word
  have hk : (W64 ((uint.Z (id % W64 64)).toNat : Int)) = id % W64 64 := by word
  ihave #Hs := Hsh $$ %((uint.Z (id % W64 64)).toNat) %hn64
  iunfold waitShard at Hs
  icases Hs with ⟨%mref, %γs, %γr, #Hnm, -, -, #Hinv⟩
  iunfold waitEsc at Hesc
  icases Hesc with ⟨%γs', %γr', %e, #Hnm', #Hr, He⟩
  rw [hk]
  ihave %Hag := ghostMapElem_agree $$ Hnm Hnm'
  cases Hag
  iapply waitShard_reclaim γi R γs γr id t g e $$ Hinv Hlc Hr Hd He

end defs

end EtcdGrove
end Perennial
