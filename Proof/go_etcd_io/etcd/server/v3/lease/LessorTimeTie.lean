/-
**The expiry tie, its pure part** (lease timing stage B, #90, step 4 item 2; `notes/lease-stage-b.md` §1.2 [M3.3],
§5; ruling 2 of #90 7522595641, per segment). Lean-first (no Rocq counterpart).

`le.mu` relates each live lease's expiry (the words `v` of the expiry map `xe`, `xv`) to the lease's expiry history
`h` (`LessorTime.lean`), at the lessor's epoch `ε`, `time`'s `startNano` `s` and whether the lessor is primary
(`demotec ≠ nil`, `pr`). Three arms (`xTie`):
- **forever**: the expiry is the zero time (`Demote`, `Recover`, `NewLessor`, a non-primary `Grant`);
- **no monotonic reading**: the expiry's wall word lacks the flag, and the history's last entry is unreachable,
  `m ≥ 2^62` (the clock stays below; `notes/lease-stage-b.md` §1.2, "Leases without a monotonic reading");
- **the current entry**: the expiry has a monotonic reading, the lessor is primary, and the history's last entry
  is of the current epoch `ε`, with monotonic value `ext' + s`. Being the last entry, it is the last of `ε`'s
  current segment: what the seal and `Renew`'s re-check read.

Each writer keeps it (the lemmas below): `Grant` appends a `.grant` entry (primary) or writes `forever`; `Renew`
appends a `.renew` entry; `Promote`'s bump loosens every tie to `xTieLoose` (the entry's epoch `≤ ε`), and its
`.promote` entry, in the fresh epoch, restores it; `Demote` writes `forever` everywhere and then may leave the
primary state; `Revoke` drops the lease (its history stays); `Recover` writes `forever`; `Checkpoint` writes no
expiry. The Iris side (the tie in `le.mu`'s time share, `lessorTimeMu`, with the primacy tie) comes next
(`notes/STATUS.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeAppend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease

section defs
variable [GooseExts]

/-- **The expiry words `v` carry a monotonic reading**: the wall word's `hasMonotonic` flag (`Time.hasMono`). -/
def xvMono (v : w64 × w64) : Prop := v.1 &&& W64 9223372036854775808 ≠ W64 0

instance (v : w64 × w64) : Decidable (xvMono v) := by unfold xvMono; infer_instance

theorem xvMono_xv (e : _root_.Perennial.time.Time) : xvMono (xv e) ↔ e.hasMono = true := by
  unfold xvMono xv _root_.Perennial.time.Time.hasMono; simp

/-- The words of the zero time, `forever` (`IsZero`). -/
def xvForever : w64 × w64 := xv (zero_val _root_.Perennial.time.Time)

/-- **The expiry tie at one live lease** (`notes/lease-stage-b.md` §1.2 [M3.3]): its expiry words `v` are
`forever`; or they have no monotonic reading and the history `h`'s last entry is unreachable (`m ≥ 2^62`); or they
have one, the lessor is primary (`pr`), and `h`'s last entry is of the current epoch `ε`, at the monotonic value
`ext' + s` (`s` the `startNano`). -/
def xTie (s : Int) (ε : Nat) (pr : Prop) (v : w64 × w64) (h : List XEntry) : Prop :=
  v = xvForever ∨
  (¬ xvMono v ∧ ∃ x, h.getLast? = some x ∧ 2 ^ 62 ≤ x.m) ∨
  (xvMono v ∧ pr ∧ ∃ x, h.getLast? = some x ∧ x.ep = ε ∧ x.m = sint.Z v.2 + s)

/-- **The tie at a lease's record** `ov` (the expiry map's lookup: none for a lease not live). -/
def xTieAt (s : Int) (ε : Nat) (pr : Prop) (ov : Option (w64 × w64)) (h : List XEntry) : Prop :=
  ∀ v, ov = some v → xTie s ε pr v h

/-- **`Promote`'s loosened tie** (between its epoch bump and the lease's `.promote` entry): as `xTie`, the third
arm's entry of an epoch `≤ ε` and the primacy dropped. -/
def xTieLoose (s : Int) (ε : Nat) (v : w64 × w64) (h : List XEntry) : Prop :=
  v = xvForever ∨
  (¬ xvMono v ∧ ∃ x, h.getLast? = some x ∧ 2 ^ 62 ≤ x.m) ∨
  (xvMono v ∧ ∃ x, h.getLast? = some x ∧ x.ep ≤ ε ∧ x.m = sint.Z v.2 + s)

end defs

section lemmas
variable [GooseExts]

/-- `forever` keeps the tie (`Demote`, `Recover`, `NewLessor`, a non-primary `Grant`). -/
theorem xTie_forever (s : Int) (ε : Nat) (pr : Prop) (h : List XEntry) : xTie s ε pr xvForever h :=
  Or.inl rfl

/-- **An entry appended with a monotonic expiry** (`Grant` primary, `Renew`): of the current epoch, the lessor
primary, at the expiry's monotonic value. -/
theorem xTie_snoc_mono {s : Int} {ε : Nat} {pr : Prop} {v : w64 × w64} (h : List XEntry) (x : XEntry)
    (hv : xvMono v) (hpr : pr) (hep : x.ep = ε) (hm : x.m = sint.Z v.2 + s) : xTie s ε pr v (h ++ [x]) :=
  Or.inr (Or.inr ⟨hv, hpr, x, by simp, hep, hm⟩)

/-- **An entry appended with an expiry without a monotonic reading**: unreachable. -/
theorem xTie_snoc_nomono {s : Int} {ε : Nat} {pr : Prop} {v : w64 × w64} (h : List XEntry) (x : XEntry)
    (hv : ¬ xvMono v) (hm : 2 ^ 62 ≤ x.m) : xTie s ε pr v (h ++ [x]) :=
  Or.inr (Or.inl ⟨hv, x, by simp, hm⟩)

/-- **A written expiry and its appended entry**: `m` is the expiry's monotonic value if it has one, an
unreachable value otherwise (`notes/lease-stage-b.md` §1.2). -/
theorem xTie_snoc {s : Int} {ε : Nat} {pr : Prop} {v : w64 × w64} (h : List XEntry) (x : XEntry)
    (hpr : pr) (hep : x.ep = ε) (hm : if xvMono v then x.m = sint.Z v.2 + s else 2 ^ 62 ≤ x.m) :
    xTie s ε pr v (h ++ [x]) := by
  by_cases hv : xvMono v
  · rw [if_pos hv] at hm; exact xTie_snoc_mono h x hv hpr hep hm
  · rw [if_neg hv] at hm; exact xTie_snoc_nomono h x hv hm

/-- The tie does not need primacy once the lessor's expiries are all `forever` or without a monotonic reading
(`Demote` leaves the primary state after writing `forever` everywhere). -/
theorem xTie_unprimary {s : Int} {ε : Nat} {pr pr' : Prop} {v : w64 × w64} {h : List XEntry}
    (ht : xTie s ε pr v h) (hv : ¬ xvMono v) : xTie s ε pr' v h := by
  rcases ht with ht | ht | ⟨hm, -⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · exact absurd hm hv

/-- Primacy gained keeps the tie (`Promote`'s fresh `demotec`). -/
theorem xTie_primary {s : Int} {ε : Nat} {pr pr' : Prop} {v : w64 × w64} {h : List XEntry}
    (ht : xTie s ε pr v h) (hp : pr') : xTie s ε pr' v h := by
  rcases ht with ht | ht | ⟨hm, -, hx⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ⟨hm, hp, hx⟩)

/-- **`Promote`'s bump loosens the tie**: an entry of `ε` is of an epoch `≤ ε + 1`. -/
theorem xTie_bump {s : Int} {ε : Nat} {pr : Prop} {v : w64 × w64} {h : List XEntry}
    (ht : xTie s ε pr v h) : xTieLoose s (ε + 1) v h := by
  rcases ht with ht | ht | ⟨hm, -, x, hl, hep, hxm⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ⟨hm, x, hl, by omega, hxm⟩)

/-- A tie is a loosened one at the same epoch. -/
theorem xTie_loose {s : Int} {ε : Nat} {pr : Prop} {v : w64 × w64} {h : List XEntry}
    (ht : xTie s ε pr v h) : xTieLoose s ε v h := by
  rcases ht with ht | ht | ⟨hm, -, x, hl, hep, hxm⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ⟨hm, x, hl, by omega, hxm⟩)

/-- **The tie at a lease's record after a write to another lease's record** (insert, update or delete at
`id ≠ id'`): unchanged. -/
theorem xTieAt_insert_ne {s : Int} {ε : Nat} {pr : Prop} (X : GMap w64 (w64 × w64)) (id id' : w64)
    (w : w64 × w64) (h : List XEntry) (hne : id ≠ id') (ht : xTieAt s ε pr (X.lookup id') h) :
    xTieAt s ε pr ((X.insert id w).lookup id') h := by
  rw [GMap.lookup_insert_ne _ _ hne]; exact ht

theorem xTieAt_delete {s : Int} {ε : Nat} {pr : Prop} (X : GMap w64 (w64 × w64)) (id id' : w64)
    (h : List XEntry) (ht : xTieAt s ε pr (X.lookup id') h) : xTieAt s ε pr ((X.delete id).lookup id') h := by
  by_cases hne : id = id'
  · subst hne; intro v hv; simp at hv
  · rw [GMap.lookup_delete_ne _ hne]; exact ht

/-- The tie at a lease's own new record. -/
theorem xTieAt_insert_eq {s : Int} {ε : Nat} {pr : Prop} (X : GMap w64 (w64 × w64)) (id : w64)
    (w : w64 × w64) (h : List XEntry) (ht : xTie s ε pr w h) : xTieAt s ε pr ((X.insert id w).lookup id) h := by
  intro v hv; simp at hv; subst hv; exact ht

/-- No record, no tie (a lease not live: its history is free to grow, e.g. by a re-grant's entry). -/
theorem xTieAt_none {s : Int} {ε : Nat} {pr : Prop} (h : List XEntry) : xTieAt s ε pr none h := by
  intro v hv; cases hv

end lemmas

/-! ### `le.mu`'s time share with the ties (the Iris side; not yet `lessorMu`'s, see the module doc) -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **The primacy tie** (`notes/lease-stage-b.md` §1.2 [M3.1]): while the lessor is primary (`demotec ≠ nil`)
`le.mu` owns the epoch `ε`'s primacy element (its share `q`), so `epochEnded γl ε` is refuted under the write lock;
once it is not, `ε` has ended. -/
def primTie (γt : LessorTimeNames) (ε : Nat) (dc : GoChan) (q : Qp) : IProp GF :=
  if dc = chan.nil then iprop(ε ↪[γt.ee]□ ()) else iprop(ε ↪[γt.ee]{#q} ())

theorem primTie_nil_intro (γt : LessorTimeNames) (ε : Nat) (q : Qp) :
    (ε ↪[γt.ee]□ () : IProp GF) ⊢ primTie γt ε chan.nil q := by
  unfold primTie; rw [if_pos rfl]

theorem primTie_own (γt : LessorTimeNames) (ε : Nat) (dc : GoChan) (q : Qp) (hdc : dc ≠ chan.nil) :
    primTie (GF := GF) γt ε dc q ⊢ ε ↪[γt.ee]{#q} () := by
  unfold primTie; rw [if_neg hdc]

/-- The primacy element persisted: the epoch ended (`Demote`, and `Promote` closing the old `demotec`). -/
theorem primTie_end (γt : LessorTimeNames) (ε : Nat) (dc : GoChan) :
    primTie (GF := GF) γt ε dc 1 ⊢ |==> ε ↪[γt.ee]□ () := by
  unfold primTie
  split
  · iintro #H; imodintro; iexact H
  · iintro H
    imod (ghostMapElem_persist (GF := GF) ε γt.ee (DFrac.own 1) ()) $$ H with #H
    imodintro; iexact H

/-- **`le.mu`'s share `q` of the lessor's time ghost, with the ties** (`notes/lease-stage-b.md` §1.2): as
`lessorTimeMu`, and every history's property is the expiry tie at the lease's record (`xTieAt`, at `startNano`
`s`, the epoch `ε` and the primacy `dc ≠ nil`), every live lease whose expiry is not `forever` has a history, and
the primacy tie. To replace `lessorTimeMu` in `lessorMu` once every writer keeps it (`notes/STATUS.md`). -/
def lessorTimeMuT (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q : Qp) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (ε : Nat) (X : GMap w64 (w64 × w64)) (H : GMap w64 GName) (s : w64),
    lessorPinT γl γt ∗
    monoNatAuthOwn γt.ep q.half ε ∗ ghostMapAuth γt.xe q X ∗
    ⌜∀ id : w64, (X.lookup id).isSome = (M.lookup id).isSome⌝ ∗
    ghostMapAuth γt.xh q.half H ∗
    ([∗map] id ↦ γh ∈ H, xhistMu γt.xh (xTieAt (sint.Z s) ε (dc ≠ chan.nil) (X.lookup id)) id γh q) ∗
    ⌜∀ (id : w64) (v : w64 × w64), X.lookup id = some v → v ≠ xvForever → (H.lookup id).isSome⌝ ∗
    globalAddr _root_.Perennial.time.startNano ↦□ s ∗ primTie γt ε dc q)

theorem xhistMu_mono (γx : GName) (φ ψ : List XEntry → Prop) (id : w64) (γh : GName) (q : Qp)
    (h : ∀ l, φ l → ψ l) : xhistMu (GF := GF) γx φ id γh q ⊢ xhistMu γx ψ id γh q := by
  unfold xhistMu
  iintro ⟨#He, %l, Ha, %Hφ⟩
  iframe He; iexists l; iframe Ha; ipureintro; exact h l Hφ

theorem xhists_mono (γx : GName) (H : GMap w64 GName) (Φ Ψ : w64 → List XEntry → Prop) (q : Qp)
    (h : ∀ id l, Φ id l → Ψ id l) :
    ([∗map] id ↦ γh ∈ H, xhistMu (GF := GF) γx (Φ id) id γh q) ⊢
      [∗map] id ↦ γh ∈ H, xhistMu γx (Ψ id) id γh q :=
  BigSepM.bigSepM_mono_of_forall (fun {k x} => xhistMu_mono γx (Φ k) (Ψ k) k x q (h k))

/-- **A lease's expiry to `forever`** (`Demote`'s, `Recover`'s writes) keeps the ties. -/
theorem lessorTimeMuT_forever (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (v : w64 × w64) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ xexpFrag γl id 1 v ⊢
      |==> (lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 xvForever) := by
  unfold lessorTimeMuT xexpFrag
  iintro ⟨⟨%γt, %ε, %X, %H, %s, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, #Hs, Hpt⟩, ⟨%γt', #Hp', Hx⟩⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  icombine HX Hx gives %Hl
  imod (ghost_map_update (GF := GF) (γ := γt.xe) xvForever) $$ HX Hx with ⟨HX, Hx⟩
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((X.insert id xvForever).lookup k)) 1 ?_ $$ Hhs
  · intro k l hk
    by_cases hik : id = k
    · subst hik; exact xTieAt_insert_eq X id _ l (xTie_forever _ _ _ l)
    · exact xTieAt_insert_ne X id k _ l hik hk
  imodintro
  isplitl [Hep HX Hxh Hhs Hpt]
  · iexists γt, ε, X.insert id xvForever, H, s
    iframe Hp Hep HX Hxh Hhs Hs Hpt
    ipureintro
    refine ⟨fun k => ?_, fun k w hkw hne => ?_⟩
    · by_cases hk : id = k
      · subst hk; rw [← HXM id, Hl]; simp
      · rw [GMap.lookup_insert_ne _ _ hk]; exact HXM k
    · by_cases hik : id = k
      · subst hik; simp at hkw; exact absurd hkw.symm hne
      · rw [GMap.lookup_insert_ne _ _ hik] at hkw; exact HXH k w hkw hne
  · iexists γt; iframe Hp Hx

/-- **A revoked lease's record goes** (`Revoke`): the ties of the others stay, its history stays. -/
theorem lessorTimeMuT_delete (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (v : w64 × w64) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ xexpFrag γl id 1 v ⊢ |==> lessorTimeMuT γl (M.delete id) dc 1 := by
  unfold lessorTimeMuT xexpFrag
  iintro ⟨⟨%γt, %ε, %X, %H, %s, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, #Hs, Hpt⟩, ⟨%γt', #Hp', Hx⟩⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  imod (ghost_map_delete (GF := GF) (γ := γt.xe)) $$ HX Hx with HX
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((X.delete id).lookup k)) 1
    (fun k l hk => xTieAt_delete X id k l hk) $$ Hhs
  imodintro
  iexists γt, ε, X.delete id, H, s
  iframe Hp Hep HX Hxh Hhs Hs Hpt
  ipureintro
  refine ⟨fun k => ?_, fun k w hkw hne => ?_⟩
  · by_cases hk : id = k
    · subst hk; simp
    · rw [GMap.lookup_delete_ne _ hk, GMap.lookup_delete_ne _ hk]; exact HXM k
  · by_cases hik : id = k
    · subst hik; simp at hkw
    · rw [GMap.lookup_delete_ne _ hik] at hkw; exact HXH k w hkw hne

/-- **A new lease's record at `forever`** (`Grant` when not primary, `ls:313`). -/
theorem lessorTimeMuT_insert_forever (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (l : Loc)
    (hM : M.lookup id = none) :
    lessorTimeMuT (GF := GF) γl M dc 1 ⊢
      |==> (lessorTimeMuT γl (M.insert id l) dc 1 ∗ xexpFrag γl id 1 xvForever) := by
  unfold lessorTimeMuT xexpFrag
  iintro ⟨%γt, %ε, %X, %H, %s, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, #Hs, Hpt⟩
  have hX : X.lookup id = none := by
    have := HXM id; rw [hM] at this; simpa using this
  imod (ghost_map_insert (GF := GF) (γ := γt.xe) id xvForever hX) $$ HX with ⟨HX, Hx⟩
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((X.insert id xvForever).lookup k)) 1 ?_ $$ Hhs
  · intro k l' hk
    by_cases hik : id = k
    · subst hik; exact xTieAt_insert_eq X id _ l' (xTie_forever _ _ _ l')
    · exact xTieAt_insert_ne X id k _ l' hik hk
  imodintro
  isplitl [Hep HX Hxh Hhs Hpt]
  · iexists γt, ε, X.insert id xvForever, H, s
    iframe Hp Hep HX Hxh Hhs Hs Hpt
    ipureintro
    refine ⟨fun k => ?_, fun k w hkw hne => ?_⟩
    · by_cases hk : id = k
      · subst hk; simp
      · rw [GMap.lookup_insert_ne _ _ hk, GMap.lookup_insert_ne _ _ hk]; exact HXM k
    · by_cases hik : id = k
      · subst hik; simp at hkw; exact absurd hkw.symm hne
      · rw [GMap.lookup_insert_ne _ _ hik] at hkw; exact HXH k w hkw hne
  · iexists γt; iframe Hp Hx

/-- Every lease of `M` whose record share is held at `w` has the record `w`. -/
theorem xexp_all (γl : GName) (γt : LessorTimeNames) (w : w64 × w64) (M : GMap w64 Loc) :
    ∀ X : GMap w64 (w64 × w64),
      lessorPinT (GF := GF) γl γt ∗ ghostMapAuth γt.xe 1 X ∗ ([∗map] id ↦ _l ∈ M, xexpFrag γl id 1 w) ⊢
        ⌜∀ id, (M.lookup id).isSome → X.lookup id = some w⌝ := by
  induction M using GMap.map_ind with
  | h0 =>
    intro X
    iintro -
    ipureintro; intro id h; simp at h
  | hins k v m hk ih =>
    intro X
    iintro ⟨#Hp, HX, Hm⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i _ => xexpFrag (GF := GF) γl i 1 w) hk).1 $$ Hm with ⟨Hv, Hm⟩
    iunfold xexpFrag at Hv
    icases Hv with ⟨%γt', #Hp', Hx⟩
    ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
    subst E
    icombine HX Hx gives %Hl
    ihave %Hr := ih X $$ [$Hp $HX $Hm]
    ipureintro
    intro id hid
    by_cases hki : k = id
    · subst hki; exact Hl
    · rw [GMap.lookup_insert_ne _ _ hki] at hid; exact Hr id hid

/-- **`Demote`'s leave of the primary state**, once every live lease's expiry is `forever` (its loop's writes):
the ties need no primacy, and the epoch's primacy element is persisted (`epochEnded`, `ls:587-590`). -/
theorem lessorTimeMuT_demote (γl : GName) (M : GMap w64 Loc) (dc : GoChan) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ ([∗map] id ↦ _l ∈ M, xexpFrag γl id 1 xvForever) ⊢
      |==> (lessorTimeMuT γl M chan.nil 1 ∗ [∗map] id ↦ _l ∈ M, xexpFrag γl id 1 xvForever) := by
  unfold lessorTimeMuT
  iintro ⟨⟨%γt, %ε, %X, %H, %s, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, #Hs, Hpt⟩, Hm⟩
  ihave %Hall := xexp_all γl γt xvForever M X $$ [$Hp $HX $Hm]
  have hf : ∀ k v, X.lookup k = some v → v = xvForever := by
    intro k v hkv
    have h1 : (M.lookup k).isSome := by rw [← HXM k, hkv]; rfl
    rw [Hall k h1] at hkv; exact (Option.some.inj hkv).symm
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (chan.nil ≠ chan.nil) (X.lookup k)) 1 ?_ $$ Hhs
  · intro k l _ v hv; rw [hf k v hv]; exact xTie_forever _ _ _ l
  imod (primTie_end γt ε dc) $$ Hpt with #Hpt
  imodintro
  iframe Hm
  iexists γt, ε, X, H, s
  iframe Hp Hep HX Hxh Hhs Hs
  isplitr
  · ipureintro; exact HXM
  isplitr
  · ipureintro; exact HXH
  iapply primTie_nil_intro
  iexact Hpt

/-- **Primacy refutes the end of the epoch** (`Grant`'s primary arm, §1.2 [M3.1]): under the write lock, the
apply thread's epoch half at `ε` and `epochEnded γl ε` mean the lessor is not primary. -/
theorem lessorTimeMuT_ended (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ epochHalf γl ε ∗ epochEnded γl ε ⊢ ⌜dc = chan.nil⌝ := by
  unfold lessorTimeMuT epochHalf epochEnded
  iintro ⟨⟨%γt, %ε0, %X, %H, %s, #Hp, Hep, -, -, -, -, -, -, Hpt⟩, ⟨%γt1, #Hp1, Ha⟩, ⟨%γt2, #Hp2, #Hee⟩⟩
  ihave %E1 := lessorPinT_agree γl γt γt1 $$ [$Hp $Hp1]
  ihave %E2 := lessorPinT_agree γl γt γt2 $$ [$Hp $Hp2]
  subst E1 E2
  ihave %Eε := monoNatAuthOwn_agree γt.ep (1 : Qp).half (1 : Qp).half ε0 ε $$ Hep Ha
  obtain ⟨-, rfl⟩ := Eε
  by_cases hdc : dc = chan.nil
  · ipureintro; exact hdc
  · ihave Hpt := primTie_own γt ε0 dc 1 hdc $$ Hpt
    icases ghostMapElem_valid_2 (K := Nat) (V := Unit) ε0 γt.ee (DFrac.own 1) DFrac.discard () () $$ Hpt Hee
      with %Hv
    exact (dfrac_own_one_op_invalid _ Hv.1).elim

end iris

end lease
end EtcdGrove
end Perennial
