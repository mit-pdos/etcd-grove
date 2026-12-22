/-
**The storage version's migration: vocabulary** (#102 item 11 stage 2, 2026-12-22; `server/storage/schema/{schema,migration,
actions,version}.go`). Lean-first (no Rocq counterpart).

- The batch transaction of the caller, by its triples at the storage version's key: `svRangeSpecIn` (the read, its value
  satisfying `SV`), `svPutSpec` (the put, of the values `V` only), `svDeleteSpec`. `svWritten`: the values the migration puts.
- `svDetects SV v`: the versions `UnsafeDetectSchemaVersion` finds over such a read; `planAccepts cur tgt`: what `newPlan`
  accepting a migration says of its two versions.
- `migStepOk`: a step `newMigrationStep` makes.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindexAny
public import Proof.github_com.Masterminds.semver.v3.CompareModel
public import Proof.github_com.Masterminds.semver.v3.Parse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema
open go_etcd_io.etcd.api.v3.version (verOf)

section pure
variable [GooseExts]

/-- What `UnsafeDetectSchemaVersion` finds, without an error, over a storage version's value that satisfies `SV`: that
value parsed, or `3.5.0` (`version.V3_5`: no value, or one that does not parse, and the consistent index's term set). -/
def schema.svDetects (SV : GoString → Prop) (v : github_com.Masterminds.semver.v3.Version) : Prop :=
  (∃ s, SV s ∧ semver.parse s = some v) ∨ ∃ o, v = verOf (W64 3) (W64 5) o

/-- What holds of `cur` and `tgt` when `newPlan` plans the migration from `cur` to `tgt` without an error: they have the
same major version, and if `tgt`'s minor version is lower, `cur`'s is one `schemaChanges` knows (`scKey`) and `tgt`'s is at least
`5` (each step down needs an entry of the version it leaves, and the lowest is `3.6`'s). The patch and
the prerelease are of any value: `newPlan` ignores them. -/
def schema.planAccepts (cur tgt : github_com.Masterminds.semver.v3.Version) : Prop :=
  cur.major' = tgt.major' ∧ (uint.Z tgt.minor' < uint.Z cur.minor' → scKey cur ∧ 5 ≤ uint.Z tgt.minor')

/-- The values a migration puts at the storage version's key: the empty string (the `3.6` step's action) and
`major.minor.0` printed (`UnsafeSetStorageVersion`, of a step's target). -/
def schema.svWritten (s : GoString) : Prop :=
  s = [] ∨ ∃ ma mi, s = semver.render (verOf ma mi go!"")

/-- `render` does not read `original`. -/
theorem schema.svWritten_render (ma mi : w64) (o : GoString) : schema.svWritten (semver.render (verOf ma mi o)) :=
  Or.inr ⟨ma, mi, rfl⟩

/-- Versions that compare equal have the same minor. -/
theorem semver.minor_of_compare {x y : github_com.Masterminds.semver.v3.Version}
    (h : semver.compare x y = W64 0) : x.minor' = y.minor' := by
  have h1 : (W64 1 : w64) ≠ W64 0 := by decide
  have h2 : (W64 (-1) : w64) ≠ W64 0 := by decide
  have hs : ∀ a b : w64, semver.cmpSeg a b = W64 0 → a = b := by
    intro a b hab
    unfold semver.cmpSeg at hab
    split at hab
    · exact absurd hab h2
    · split at hab
      · exact absurd hab h1
      · word
  unfold semver.compare at h
  by_cases hM : semver.cmpSeg x.major' y.major' = W64 0
  · by_cases hm : semver.cmpSeg x.minor' y.minor' = W64 0
    · exact hs _ _ hm
    · rw [if_neg (not_not_intro hM), if_pos hm] at h
      exact absurd h hm
  · rw [if_pos hM] at h
    exact absurd h hM

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `svValsA` (what `UnsafeRange` returns for the storage version's key) whose first value, if any, satisfies `SV`. -/
def schema.svValsIn (SV : GoString → Prop) (Tok : IProp GF) (vs : GoSlice) : IProp GF :=
  iprop(∃ ss : List GoSlice, vs ↦*□ ss ∗ (⌜ss = []⌝ ∨ ∃ (s : GoSlice) (rest : List GoSlice), ⌜ss = s :: rest⌝ ∗
    □ (Tok -∗ ∃ (dq : DFrac) (bs : List w8), ⌜SV bs⌝ ∗ s ↦*{dq} bs ∗ (s ↦*{dq} bs -∗ Tok))))

instance schema.svValsIn_persistent (SV : GoString → Prop) (Tok : IProp GF) (vs : GoSlice) :
    Persistent (schema.svValsIn SV Tok vs) := by
  unfold schema.svValsIn; infer_instance

/-- **The raw read of the storage version, of values in `SV`**: `svRangeSpec` (`UnsafeRange` of the `Meta` bucket's
`storageVersion` key, no end key, limit 1, holding `Tok`) whose value, if any, satisfies `SV`. -/
def schema.svRangeSpecIn (r : GoInterfaceOk) (SV : GoString → Prop) (Tok : IProp GF) : IProp GF :=
  iprop(∀ (b : GoInterface) (key : GoSlice) (Φ : val → IProp GF),
    globalAddr schema.Meta ↦□ b -∗ key ↦*□ schema.svKeyBytes -∗ Tok -∗
    (∀ (ks vs : GoSlice), schema.svValsIn SV Tok vs ∗ Tok -∗ Φ (PairV #ks #vs)) -∗
    WP (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #b)) (Val #key))
          (Val #(slice.nil))) (Val #(W64 1))) {{ Φ }})

/-- `svRangeSpec` is the read whose value satisfies nothing in particular. -/
theorem schema.svRangeSpecIn_of (r : GoInterfaceOk) (Tok : IProp GF) :
    svRangeSpec r Tok ⊢ schema.svRangeSpecIn r (fun _ => True) Tok := by
  iintro Hr
  iunfold svRangeSpec at Hr
  unfold schema.svRangeSpecIn
  iintro %b %key %Φ #HM #Hk HT HΦ
  iapply Hr $$ %b %key %Φ HM Hk HT
  iintro %ks %vs ⟨#Hv, HT⟩
  iapply HΦ $$ %ks %vs
  iframe HT
  iunfold svValsA at Hv
  unfold schema.svValsIn
  icases Hv with ⟨%ss, #Hss, (%h | ⟨%s, %rest, %h, #Hacc⟩)⟩
  · iexists ss; iframe Hss; ileft; ipureintro; exact h
  · iexists ss; iframe Hss; iright; iexists s, rest
    isplitr
    · ipureintro; exact h
    iintro !> HT
    icases Hacc $$ HT with ⟨%dq, %bs, Hs, Hb⟩
    iexists dq, bs
    iframe Hs Hb

/-- `svRangeSpecIn` with `G` added to the token (kept with it). -/
theorem schema.svRangeSpecIn_frame (r : GoInterfaceOk) (SV : GoString → Prop) (Tok G : IProp GF) :
    schema.svRangeSpecIn r SV Tok ⊢ schema.svRangeSpecIn r SV iprop(Tok ∗ G) := by
  iintro Hr
  iunfold schema.svRangeSpecIn at Hr
  unfold schema.svRangeSpecIn
  iintro %b %key %Φ #HM #Hk ⟨HT, HG⟩ HΦ
  iapply Hr $$ %b %key %Φ HM Hk HT
  iintro %ks %vs ⟨#Hv, HT⟩
  iapply HΦ $$ %ks %vs
  isplitr [HT HG]
  · iunfold schema.svValsIn at Hv
    unfold schema.svValsIn
    icases Hv with ⟨%ss, #Hss, (%h | ⟨%s, %rest, %h, #Hacc⟩)⟩
    · iexists ss; iframe Hss; ileft; ipureintro; exact h
    · iexists ss; iframe Hss; iright; iexists s, rest
      isplitr
      · ipureintro; exact h
      iintro !> ⟨HT, HG⟩
      icases Hacc $$ HT with ⟨%dq, %bs, %hbs, Hs, Hb⟩
      iexists dq, bs
      iframe Hs
      isplitr
      · ipureintro; exact hbs
      iintro Hs
      iframe HG
      iapply Hb $$ Hs
  · iframe HT HG

/-- **The put of the storage version, of a value in `V`**: `tx.UnsafePut(Meta, MetaStorageVersionName, val)`, holding
`Tok`, for every `val` holding (read-only) a value that satisfies `V`; no other value is put. The caller gives a time receipt of
a step of its own, which counts the put (the backend counts a session's operations in an `int`). -/
def schema.svPutSpec (tx : GoInterfaceOk) (V : GoString → Prop) (Tok : IProp GF) : IProp GF :=
  iprop(□ ∀ (b : GoInterface) (key val : GoSlice) (bs : GoString), ⌜V bs⌝ -∗
    {{ globalAddr schema.Meta ↦□ b ∗ key ↦*□ schema.svKeyBytes ∗ val ↦*□ bs ∗ Tok ∗ ⧗ 1 }}
      (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #b)) (Val #key)) (Val #val))
    {{ RET #(); Tok }})

instance schema.svPutSpec_persistent (tx : GoInterfaceOk) (V : GoString → Prop) (Tok : IProp GF) :
    Persistent (schema.svPutSpec tx V Tok) := by
  unfold schema.svPutSpec; infer_instance

/-- A put of the values `V` is one of fewer values. -/
theorem schema.svPutSpec_mono (tx : GoInterfaceOk) (V V' : GoString → Prop) (Tok : IProp GF) (h : ∀ s, V' s → V s) :
    schema.svPutSpec tx V Tok ⊢ schema.svPutSpec tx V' Tok := by
  iintro #H
  iunfold schema.svPutSpec at H
  unfold schema.svPutSpec
  iintro !> %b %key %val %bs %hbs
  iapply H $$ %b %key %val %bs
  ipureintro; exact h _ hbs

/-- **The delete of the storage version**: `tx.UnsafeDelete(Meta, MetaStorageVersionName)`, holding `Tok`, for a
time receipt (`svPutSpec`'s). -/
def schema.svDeleteSpec (tx : GoInterfaceOk) (Tok : IProp GF) : IProp GF :=
  iprop(□ ∀ (b : GoInterface) (key : GoSlice),
    {{ globalAddr schema.Meta ↦□ b ∗ key ↦*□ schema.svKeyBytes ∗ Tok ∗ ⧗ 1 }}
      (App (App (Val #(methods tx.ty go!"UnsafeDelete" tx.v)) (Val #b)) (Val #key))
    {{ RET #(); Tok }})

instance schema.svDeleteSpec_persistent (tx : GoInterfaceOk) (Tok : IProp GF) :
    Persistent (schema.svDeleteSpec tx Tok) := by
  unfold schema.svDeleteSpec; infer_instance

/-- **A migration step** (`newMigrationStep`'s; read-only): its target is some `major.minor.0`, and each of its actions
sets the storage version's key to the empty string or deletes it (`svAct`). -/
def schema.migStepOk (st : migrationStep) : IProp GF :=
  iprop(⌜∃ ma mi o, st.target' = verOf ma mi o⌝ ∗ ∃ acts : List GoInterface, st.actions' ↦*□ acts ∗
    □ ∀ a : GoInterface, ⌜a ∈ acts⌝ -∗ svAct a)

instance schema.migStepOk_persistent (st : migrationStep) : Persistent (schema.migStepOk (GF := GF) st) := by
  unfold schema.migStepOk; infer_instance

/-- What `restoreFieldValueAction` returns for the key `k` of the bucket `b` when the values read are `ss`: the action that
sets the key back to its value, or, if there was none, the one that deletes it. -/
def schema.restores (b : GoInterface) (k : GoSlice) (ss : List GoSlice) (a : GoInterfaceOk) : IProp GF :=
  match ss with
  | [v] => iprop(∃ p : Loc, ⌜a = ⟨go.GoType.PointerType setKeyAction.ty, #p⟩⌝ ∗ p ↦□ setKeyAction.mk b k v)
  | _ => iprop(∃ p : Loc, ⌜a = ⟨go.GoType.PointerType deleteKeyAction.ty, #p⟩⌝ ∗ p ↦□ deleteKeyAction.mk b k)

instance schema.restores_persistent (b : GoInterface) (k : GoSlice) (ss : List GoSlice) (a : GoInterfaceOk) :
    Persistent (schema.restores (GF := GF) b k ss a) := by
  unfold schema.restores; split <;> infer_instance

/-- `tx.UnsafeRange(b, k, nil, 1)` runs from `P` and returns the values `ss` (read-only) with `M ss`. -/
def schema.rangeDoes (tx : GoInterfaceOk) (b : GoInterface) (k : GoSlice) (P : IProp GF) (M : List GoSlice → IProp GF) :
    IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, P -∗ (∀ (ks vs : GoSlice), (∃ ss : List GoSlice, vs ↦*□ ss ∗ M ss) -∗ Φ (PairV #ks #vs)) -∗
    WP (App (App (App (App (Val #(methods tx.ty go!"UnsafeRange" tx.v)) (Val #b)) (Val #k)) (Val #(slice.nil))) (Val #(W64 1)))
      {{ Φ }})

/-- `tx.UnsafePut(b, k, v)` runs from `P`, for a time receipt (`svPutSpec`'s), to `Q`. -/
def schema.putDoes (tx : GoInterfaceOk) (b : GoInterface) (k v : GoSlice) (P Q : IProp GF) : IProp GF :=
  iprop({{ P ∗ ⧗ 1 }} (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #b)) (Val #k)) (Val #v)) {{ RET #(); Q }})

/-- `tx.UnsafeDelete(b, k)` runs from `P`, for a time receipt, to `Q`. -/
def schema.deleteDoes (tx : GoInterfaceOk) (b : GoInterface) (k : GoSlice) (P Q : IProp GF) : IProp GF :=
  iprop({{ P ∗ ⧗ 1 }} (App (App (Val #(methods tx.ty go!"UnsafeDelete" tx.v)) (Val #b)) (Val #k)) {{ RET #(); Q }})

instance schema.rangeDoes_persistent (tx : GoInterfaceOk) (b : GoInterface) (k : GoSlice) (P : IProp GF)
    (M : List GoSlice → IProp GF) : Persistent (schema.rangeDoes tx b k P M) := by
  unfold schema.rangeDoes; infer_instance

instance schema.putDoes_persistent (tx : GoInterfaceOk) (b : GoInterface) (k v : GoSlice) (P Q : IProp GF) :
    Persistent (schema.putDoes tx b k v P Q) := by
  unfold schema.putDoes; infer_instance

instance schema.deleteDoes_persistent (tx : GoInterfaceOk) (b : GoInterface) (k : GoSlice) (P Q : IProp GF) :
    Persistent (schema.deleteDoes tx b k P Q) := by
  unfold schema.deleteDoes; infer_instance

/-- `a.unsafeDo(tx)`, on the interface value `a`, from `P`, returns a revert action and an error with `Q`. -/
def schema.actionDoes (tx a : GoInterfaceOk) (P : IProp GF) (Q : GoInterface → GoInterface → IProp GF) : IProp GF :=
  iprop({{ P }} (App (Val #(methods a.ty go!"unsafeDo" a.v)) (Val #(GoInterface.ok tx)))
    {{ (rev err : GoInterface), RET (PairV #rev #err); Q rev err }})

/-- `a.unsafeDo(tx)` undoes: from `P` it succeeds, with `Q`. -/
def schema.actionUndoes (tx a : GoInterfaceOk) (P Q : IProp GF) : IProp GF :=
  schema.actionDoes tx a P (fun _ err => iprop(⌜err = GoInterface.nil⌝ ∗ Q))

instance schema.actionDoes_persistent (tx a : GoInterfaceOk) (P : IProp GF) (Q : GoInterface → GoInterface → IProp GF) :
    Persistent (schema.actionDoes tx a P Q) := by
  unfold schema.actionDoes; infer_instance

instance schema.actionUndoes_persistent (tx a : GoInterfaceOk) (P Q : IProp GF) :
    Persistent (schema.actionUndoes tx a P Q) := by
  unfold schema.actionUndoes; infer_instance

end defs

end EtcdGrove
end Perennial
