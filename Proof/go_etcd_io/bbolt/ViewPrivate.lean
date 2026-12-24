/- A private reader keeps the closer and the whole writer right with
the mapping intact. Neither error branch of Begin(false) is possible. -/
module

public import Spec.go_etcd_io.bbolt.Open
public import Spec.go_etcd_io.bbolt.DB__View

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.bbolt
open Fs Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.bbolt.Assumptions]

/-- Keep the mapping flag that the ordinary post drops at Open. -/
def openGotM [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (hd : OpenHold GF) (γ : BoltName) (i : Ino) (D : Data) : IProp GF :=
  match hd with
  | .caller sy => iprop(boltState γ 1 D ∗ boltCloser γ ∗ boltWrM γ 1 false true ∗
      (⌜sy = true⌝ -∗ boltSyncs γ))
  | _ => openGot hd γ i D

/-- The ordinary Open triple, retaining the mapping flag in caller mode. -/
abbrev Open.spec_private : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (hd : OpenHold GF) (N : Namespace) (l : Nat) (R : Roots) (d b : GoString)
    (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (mode : w32) (opts : Loc) (dqo : DFrac) (o : OptsM)
    (D : Data),
  NameOk b → mode &&& W32 0o600 = W32 0o600 → openPrem hd h b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv ∗ ⌜↑N ## ↑osN⌝ ∗
      osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ openHold hd N d j b h D ∗
      openOpts hd opts dqo o ∗ ⌜o.ok⌝ ∗ (⌜o.logger = GoInterface.nil⌝ ∨ boltLogger o.logger) }}
    (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #(child d b))) (Val #mode)) (Val #opts))
  {{ (db : Loc) (err : GoInterface), RET (PairV #db #err); openOpts hd opts dqo o ∗
      osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      (∃ oc : Option (Nat × Nat × Ino), openOut hd j b h oc ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : BoltName) (i : Ino),
            ⌜γ.ns = N ∧ γ.lvl = l ∧ crIno b h oc i ∧ openFits hd (child d b) ∧ γ.path = child d b⌝ ∗
            isBolt db γ ∗ boltIno γ i ∗ openGotM hd γ i D) ∨
         ⌜err ≠ GoInterface.nil ∧
           ((∀ J, h.cur !! b ≠ some (.dir J)) → ¬ FsNoErr ∨ ¬ PathFits (child d b))⌝)) }}

/-- A private View calls the callback and returns its result. -/
abbrev DB.View.spec_private : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (db : Loc) (γ : BoltName) (fn : GoFunc)
    (P : Data × Nat → IProp GF) (R : GoInterface → IProp GF),
  {{ isBolt (GF := GF) db γ ∗ levelTok γ.lvl ∗ boltCloser γ ∗ boltWrM γ 1 false true ∗
      ncAUd nc (fun P' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ boltStateV γ q D ν, COMM P' (D, ν) }>)) P ∗
      (∀ (tx : Loc) (D : Data) (ν : Nat),
        txDB tx γ db -∗ boltTx tx γ (1 : Qp).half (TxView.ro D) -∗ P (D, ν) -∗ boltSynced γ ν -∗
        WP (App (Val #fn) (Val #tx)) {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗
          boltTx tx γ (1 : Qp).half (TxView.ro D) ∗ R err }}) }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"View")) (Val #fn))
  {{ (err : GoInterface), RET #err; levelTok γ.lvl ∗
      boltCloser γ ∗ R err }}

end Perennial.EtcdGrove.bbolt
