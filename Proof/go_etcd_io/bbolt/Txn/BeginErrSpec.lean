/- Internal read and write guarantees shared by Begin and View. -/
module

public import Spec.go_etcd_io.bbolt.Api
public import Proof.go_etcd_io.bbolt.Inv.Wr
public import Proof.errors.StorageError

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.bbolt
open Fs Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

/- `DB.Begin_err.spec`: an internal helper spec (session S3f moved it out of `Spec/`): `DB.Begin.spec`
without the file extension's instance binder (a section variable here); `DB.Begin.wp_proof` is this
proof's instance at `g = false`. For a read at `g = true`, the caller lends
its mapped writer right and closer, and the error branch is excluded. -/
section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- A caller keeping the whole mapped writer right also keeps the closer. -/
def readGuard (B : BNs) (g : Bool) : IProp GF :=
  if g then iprop(ghostVar B.clo 1 () ∗ boltWrDef B 1 false true) else emp

/-- **The internal `DB.Begin`** (design §3.13, B1): `DB.Begin.spec`'s statement with
`storageErr err` in its error branch (every error it returns is an `errors.New` one:
`ErrDatabaseNotOpen`, `ErrInvalidMapping`, `ErrDatabaseReadOnly`), what `Open` needs to log a
failed `Begin` with `%v`; and (maintainer 12, item 6) `tx = nil` on an error (`beginTx` and
`beginRWTx` return `nil, err`; `Open` calls `tx.Commit()` only if `tx != nil`). The read post's synced mark is
`syncedB` (B9), which `DB.Begin.spec` seals as `boltSynced`. -/
abbrev DB.Begin_err.spec : Prop :=
  ∀ (g nc : Bool) (db : Loc) (γ : BoltName) (w : Bool) (Q : Data × Nat → IProp GF) (q : Qp) (s m cl : Bool),
  {{ isBolt (GF := GF) db γ ∗
      (if w then iprop(boltWrM γ q s m ∗ (if cl then boltCloser γ else emp)) else iprop(levelTok γ.lvl ∗ readGuard (bnsOf γ.gs γ.lvl) g ∗
        ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
          <{ boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q)) }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"Begin")) (Val #w))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ txDB tx γ db ∗ ∃ D : Data,
        (if w then iprop(boltTx tx γ 1 (TxView.wr D) ∗ txWr tx γ q ∗ (if cl then boltCloser γ else emp))
         else iprop(boltTx tx γ 1 (TxView.ro D) ∗ readGuard (bnsOf γ.gs γ.lvl) g ∗
           ∃ ν, Q (D, ν) ∗ syncedB (bnsOf γ.gs γ.lvl) ν))) ∨
      (⌜err ≠ GoInterface.nil ∧ tx = null⌝ ∗ storageErr err ∗
        (if w then iprop(boltWr γ q s ∗ (if cl then boltCloser γ else emp) ∗
          ⌜q = 1 → m = true → cl = true → False⌝) else iprop(⌜g = false⌝ ∗ levelTok γ.lvl ∗
          ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
            <{ boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q))) }}

end spec

end Perennial.EtcdGrove.bbolt
