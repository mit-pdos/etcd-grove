/-
The declarations `pbN`, `pbMsg`, `pbMsg_persistent`, `pbMsg_ufWire`, `pbMsg_alloc` (and, since
2026-12-03, the size cache's flag: `pbCacheSt`, `pbCacheInv`, `pbFresh` and their lemmas) of
`Proof/go_etcd_io/raft/v3/InvPb.lean`, split from it so that the WAL
(`Proof/go_etcd_io/etcd/server/v3/storage/wal/`) imports them without the rest (until 2026-11-15 an
extract of `etc/gen-part-copies.py` for the part `LinuxFs/`; notes/wal-lean-integration.md). The
source imports this module.
-/
module

public import Proof.go_etcd_io.raft.v3.PbModel
public import Proof.go_etcd_io.raft.v3.PbLevelCells
public import Proof.google_golang_org.protobuf.proto.PbCache
public import Perennial.Ghost.DGhostVar
public import Proof.google_golang_org.protobuf.proto.PbSchema
public import GeneratedProof.google_golang_org.protobuf.internal.impl
public import GeneratedProof.go_etcd_io.raft.v3.raftpb

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section extract
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The namespace of the hidden-field invariants. -/
def pbN : Namespace := nroot.@"protobuf"

/-- **The size cache's ghost state** (`notes/decisions.md`, "raft's `pbMsg` with a size-cache flag"; as
walpb's `recCacheSt`): a monotone flag `γ`, unset (`none`, owned by the invariant) until any recomputing
`PbModelSize` of the frozen level (an uncached call, or a cached one that reads 0 and recomputes) sets it
to the size `n` it stored (`some n`, persistent); from then on
the cache holds `cacheStore n` and the level's visible fields are frozen at a content of size `n` (below
`2^63`) with the unknown fields `uf` (`pbCells`, the type's carrier, `PbLevelCells.lean`), which every
later store agrees with. -/
def pbCacheSt (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (γ : GName) (sc : w32) :
    Option Nat → IProp GF
  | none => iprop(dghostVar γ (DFrac.own 1) (none : Option Nat))
  | some n => iprop(dghostVar γ DFrac.discard (some n) ∗ ⌜sc = cacheStore n ∧ n < 2 ^ 63⌝ ∗
      pbCells T l uf n)

instance pbCacheSt_timeless (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (γ : GName)
    (sc : w32) (o : Option Nat) : Timeless (pbCacheSt (GF := GF) T l uf γ sc o) := by
  cases o
  · simp only [pbCacheSt]; infer_instance
  · simp only [pbCacheSt]; infer_instance

/-- **The invariant of a level's runtime-written hidden fields** (`state`, `sizeCache`; protobuf-go's
runtime writes them: the message-info cache and the size cache), with the size cache's flag `γ`. -/
def pbCacheInv (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) (γ : GName) :
    IProp GF :=
  iprop(inv pbN iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32)
      (o : Option Nat),
    l.[T, go!"state"] ↦ st ∗ l.[T, go!"sizeCache"] ↦ sc ∗ pbCacheSt T l uf γ sc o))

instance pbCacheInv_persistent (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8)
    (γ : GName) : Persistent (pbCacheInv (GF := GF) T l uf γ) := by
  unfold pbCacheInv; infer_instance

/-- **The hidden fields** of the protobuf object at `l` of Go type `T` (the Lean struct of a
generated message), its unknown fields' bytes `uf`: `state` and `sizeCache` in an invariant with the size
cache's flag (`pbCacheInv`, written out so that `etc/axiom-tok-check.py`'s walk meets the neutral `inv` at
`pbMsg`'s own depth; its ghost name existential), the unknown fields frozen beside it
(nothing writes a handed-out message's unknown fields: `notes/axiom-review/pbmsg-uf-frozen.md`; as
walpb's `recHidden`, so that a method reads them by a non-atomic load), and `uf` as protobuf-go's decoder
leaves it at the type's schema (`ufWire (pbSchemaOf (PbGoType.goTy T)) uf`, `PbSchema.lean`; `[v6a]` 3):
what a frozen message's wire content reads its unknown fields' validity from. (Until 2026-12-03 the
unknown fields were in the invariant too: `notes/decisions.md`, "stage S3d: raft's `pbMsg` with frozen
unknown fields"; and the invariant said nothing of the cache: "raft's `pbMsg` with a size-cache flag".) -/
def pbMsg (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) : IProp GF :=
  iprop((∃ γ, inv pbN iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32)
      (o : Option Nat),
    l.[T, go!"state"] ↦ st ∗ l.[T, go!"sizeCache"] ↦ sc ∗ pbCacheSt T l uf γ sc o)) ∗
    (∃ us : GoSlice, l.[T, go!"unknownFields"] ↦□ us ∗ us ↦*□ uf) ∗
    ⌜ufWire (pbSchemaOf (PbGoType.goTy T)) uf⌝)

instance pbMsg_persistent (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) :
    Persistent (pbMsg (GF := GF) T l uf) := by
  unfold pbMsg; infer_instance

/-- A message's unknown fields are as the decoder leaves them, at its type's schema. -/
theorem pbMsg_ufWire (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) :
    pbMsg (GF := GF) T l uf ⊢ ⌜ufWire (pbSchemaOf (PbGoType.goTy T)) uf⌝ := by
  unfold pbMsg
  iintro ⟨-, -, %H⟩
  ipureintro; exact H

/-- **Allocating the hidden fields' invariant**, the flag unset. -/
theorem pbCacheInv_alloc (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8)
    (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32) (E : CoPset) :
    ⊢ (l.[T, go!"state"] ↦ st : IProp GF) -∗ l.[T, go!"sizeCache"] ↦ sc -∗
      |={E}=> ∃ γ, pbCacheInv T l uf γ := by
  iintro Hst Hsc
  imod dghostVar_alloc (GF := GF) (none : Option Nat) with ⟨%γ, Hγ⟩
  imod inv_alloc pbN E (iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState)
      (sc : w32) (o : Option Nat),
    l.[T, go!"state"] ↦ st ∗ l.[T, go!"sizeCache"] ↦ sc ∗ pbCacheSt T l uf γ sc o)) $$ [Hst Hsc Hγ]
    with #Hinv
  · inext
    iexists st, sc, none
    iframe
    simp only [pbCacheSt]
    iexact Hγ
  imodintro
  iexists γ
  unfold pbCacheInv
  iexact Hinv

/-- The hidden fields of a protobuf object made into its invariant and frozen (once, at allocation). -/
theorem pbMsg_alloc (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc)
    (st : google_golang_org.protobuf.internal.impl.MessageState)
    (sc : w32) (us : GoSlice) (uf : List w8) (E : CoPset)
    (huf : ufWire (pbSchemaOf (PbGoType.goTy T)) uf) :
    (l.[T, go!"state"] ↦ st ∗ l.[T, go!"sizeCache"] ↦ sc ∗ l.[T, go!"unknownFields"] ↦ us ∗
      us ↦* uf : IProp GF) ⊢ |={E}=> pbMsg T l uf := by
  iintro ⟨H1, H2, H3, H4⟩
  unfold pbMsg
  imod pbCacheInv_alloc T l uf st sc E $$ H1 H2 with ⟨%γ, #Hi⟩
  iunfold pbCacheInv at Hi
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H3 with #H3
  imod ownSlice_persist _ _ _ $$ H4 with #H4
  imodintro
  isplitr
  · iexists γ; iexact Hi
  isplitl
  · iexists us
    iframe H3 H4
  · ipureintro; exact huf

/-- **The level's size cache is fresh, for good** (the `PbCodecOk` witness of a type with a carrier,
persistent): its flag is set to the size `n`, so the cache holds `cacheStore n` now and in every later
state. Left by a recomputing `PbModelSize` of the frozen level. -/
def pbFresh (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) (n : Nat) :
    IProp GF :=
  iprop(∃ γ, pbCacheInv T l uf γ ∗ dghostVar γ DFrac.discard (some n))

instance pbFresh_persistent (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8)
    (n : Nat) : Persistent (pbFresh (GF := GF) T l uf n) := by
  unfold pbFresh pbCacheInv; infer_instance

/-- **The invariant a size call uses**: the caller's witness's when it holds one (`fr`), with the flag
set to the size, else the level's own. -/
theorem pbFresh_opt (T : Type) [PbGoType T] [PbLevelCells GF T] (l : Loc) (uf : List w8) (n : Nat)
    (fr : Bool) :
    pbMsg (GF := GF) T l uf ⊢ (if fr then pbFresh T l uf n else iprop(True)) -∗
      ∃ γ, pbCacheInv T l uf γ ∗ (if fr then dghostVar γ DFrac.discard (some n) else iprop(True)) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold pbMsg pbCacheInv
    iintro ⟨⟨%γ, #Hinv⟩, -, -⟩ -
    iexists γ
    iframe Hinv
  · simp only [↓reduceIte]
    unfold pbFresh
    iintro - ⟨%γ, #Hinv, #Hg⟩
    iexists γ
    iframe Hinv Hg

/-- **What the flag says of the cache**, to a caller holding the witness: it holds `cacheStore` of the
size, below `2^63`. -/
theorem pbCacheSt_opt (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (γ : GName) (sc : w32)
    (o : Option Nat) (n : Nat) (fr : Bool) :
    pbCacheSt (GF := GF) T l uf γ sc o ⊢
      (if fr then dghostVar γ DFrac.discard (some n) else iprop(True)) -∗
      pbCacheSt T l uf γ sc o ∗ ⌜fr = true → sc = cacheStore n ∧ n < 2 ^ 63⌝ := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Ho -
    iframe Ho
    ipureintro; intro h; cases h
  · simp only [↓reduceIte]
    cases o
    · simp only [pbCacheSt]
      iintro Ho #Hg
      ihave %h := dghostVar_agree _ _ _ _ _ $$ Ho Hg
      cases h
    · simp only [pbCacheSt]
      iintro ⟨#Ho, %Hsc, #Hc⟩ #Hg
      ihave %h := dghostVar_agree _ _ _ _ _ $$ Ho Hg
      cases h
      iframe Ho Hc
      isplitr
      · ipureintro; exact Hsc
      ipureintro
      intro _
      exact Hsc

/-- **A store by a recomputing size call of the frozen level keeps the flag's claim, and sets it**: the
storer holds the level's cells at the size `s` it computed and stores `v`, which is `cacheStore s` when
`s` fits an `int`. If the flag was set, the cells agree with those it recorded, so it was set to `s`; if
not, it is set now (when `s` fits). Either way the flag is then `s` (`pbFresh`). -/
theorem pbCacheSt_store_set (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (γ : GName)
    (sc : w32) (o : Option Nat) (s : Nat) (v : w32) (hv : s < 2 ^ 63 → v = cacheStore s) :
    pbCacheSt (GF := GF) T l uf γ sc o ⊢ pbCells T l uf s -∗
      |==> ∃ o', pbCacheSt T l uf γ v o' ∗
        (⌜s < 2 ^ 63⌝ -∗ dghostVar γ DFrac.discard (some s)) := by
  cases o
  · simp only [pbCacheSt]
    iintro Ho #Hc
    by_cases hs : s < 2 ^ 63
    · imod dghostVar_update (some s) γ none $$ Ho with Ho
      imod dghostVar_persist γ 1 _ $$ Ho with #Ho
      imodintro
      iexists some s
      isplitl
      · dsimp only
        iframe Ho Hc
        ipureintro; exact ⟨hv hs, hs⟩
      · iintro _; iexact Ho
    · imodintro
      iexists none
      dsimp only
      iframe Ho
      iintro %h
      exact absurd h hs
  · rename_i n
    simp only [pbCacheSt]
    iintro ⟨#Ho, %Hn, #Hc'⟩ #Hc
    ihave %he := PbLevelCells.cells_agree l uf n s $$ Hc' Hc
    subst he
    imodintro
    iexists some n
    isplitl
    · dsimp only
      iframe Ho Hc'
      ipureintro; exact ⟨hv Hn.2, Hn.2⟩
    · iintro _; iexact Ho

/-- **A store by a recomputing size call of a level held at some fraction** (the fields in `R`): every
carrier of the level is at the size `s` the call computed (`hag`: `R`'s fields agree with any carrier's),
so the store of `v` (`cacheStore s`, when `s` fits an `int`) keeps the flag's claim; when the level is
frozen (`P`, e.g. `dq = DFrac.discard`) its fields are a carrier (`hset`) and the flag is then `s`
(`pbCacheSt_store_set`). -/
theorem pbCacheSt_store (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (γ : GName)
    (sc : w32) (o : Option Nat) (s : Nat) (v : w32) (hv : s < 2 ^ 63 → v = cacheStore s)
    (R : IProp GF) (hag : R ⊢ ∀ n, pbCells T l uf n -∗ ⌜n = s⌝ ∗ R) (P : Prop)
    (hset : P → R ⊢ pbCells T l uf s ∗ R) :
    pbCacheSt (GF := GF) T l uf γ sc o ⊢ R -∗
      |==> ((∃ o', pbCacheSt T l uf γ v o') ∗ R ∗
        (⌜P ∧ s < 2 ^ 63⌝ -∗ dghostVar γ DFrac.discard (some s))) := by
  by_cases hP : P
  · iintro Ho HR
    ihave ⟨#Hc, HR⟩ := hset hP $$ HR
    imod pbCacheSt_store_set T l uf γ sc o s v hv $$ Ho Hc with ⟨%o', Ho, Hrf⟩
    imodintro
    iframe HR
    isplitl [Ho]
    · iexists o'; iexact Ho
    · iintro %h; iapply Hrf; ipureintro; exact h.2
  · cases o
    · simp only [pbCacheSt]
      iintro Ho HR
      imodintro
      iframe HR
      isplitl [Ho]
      · iexists none; iexact Ho
      · iintro %h; exact absurd h.1 hP
    · rename_i n
      simp only [pbCacheSt]
      iintro ⟨#Ho, %Hn, #Hc'⟩ HR
      ihave ⟨%he, HR⟩ := hag $$ HR %n Hc'
      subst he
      imodintro
      iframe HR
      isplitr
      · iexists some n
        dsimp only
        iframe Ho Hc'
        ipureintro; exact ⟨hv Hn.2, Hn.2⟩
      · iintro %h; exact absurd h.1 hP

/-- **At a type whose carrier is never there** (`pbLevelCellsFalse`, `PbLevelCells.lean`) the flag is
never set, so a store of any value keeps the invariant. -/
theorem pbCacheSt_false_any (T : Type) [PbLevelCells GF T]
    (hF : ∀ l uf n, pbCells (GF := GF) T l uf n ⊢ False) (l : Loc) (uf : List w8) (γ : GName)
    (sc v : w32) (o : Option Nat) :
    pbCacheSt (GF := GF) T l uf γ sc o ⊢ pbCacheSt T l uf γ v o := by
  cases o
  · simp only [pbCacheSt]; exact .rfl
  · simp only [pbCacheSt]
    iintro ⟨-, -, H⟩
    ihave %hf : ⌜False⌝ $$ [H]
    · iapply hF; iexact H
    exact hf.elim

end extract

end EtcdGrove
end Perennial
