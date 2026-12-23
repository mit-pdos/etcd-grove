/-
**A partly filled read-only `TxnResponse`** (the axiom `proto.Size.wp_proof`'s retirement, 2026-12-23): what a
read-only transaction whose context is done during a range returns with its error (`txn.Txn.specRead`), and what
the server's deferred warning sizes (`txn.WarnOfExpensiveReadOnlyTxnRequest`: `proto.Size(resp)`). Its elements
are `ResponseOp`s frozen (`respOpRoC`) or still as `newTxnResp` made them, a range's wrapper around a nil
`*RangeResponse` (`respOpRangeNil`), a value protobuf's codec has no content for (`RespOpC`: a member of a oneof
is not nil), so not `txnRespRoC`/`txnRespLent`. Its size is still computed (a nil `*RangeResponse` counts `0`), and
stores the caches; no level's cache is ever flagged fresh, since a flag holds the level's frozen content
(`pbCells`), which this value is not (`respOpRangeNil_cells`, `txnRespPart_cells`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseLent
public import Perennial.Golang.Theory.Unsafe

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*ResponseOp` holding a range's wrapper whose `ResponseRange` is still nil** (read-only; its hidden
fields in `pbMsg`, no unknown fields). -/
def respOpRangeNil (p : Loc) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ (∃ w : Loc, p.[etcdserverpb.ResponseOp, go!"Response"] ↦□
      (interface.mkOk respOpTyR #w : GoInterface) ∗ ⌜w ≠ null⌝ ∗
      w.[etcdserverpb.ResponseOp_ResponseRange, go!"ResponseRange"] ↦□ (null : Loc)) ∗
    pbMsg etcdserverpb.ResponseOp p [])

instance respOpRangeNil_persistent (p : Loc) : Persistent (respOpRangeNil (GF := GF) p) := by
  unfold respOpRangeNil; infer_instance

/-- **An element of a partly filled reply**: frozen, or a range not answered yet. -/
def respOpPart (p : Loc) : IProp GF :=
  iprop(respOpRangeNil p ∨ ∃ c : RespOpC, respOpRoC p c)

instance respOpPart_persistent (p : Loc) : Persistent (respOpPart (GF := GF) p) := by
  unfold respOpPart
  have : ∀ c, Persistent (respOpRoC (GF := GF) p c) := respOpRoC_pers p
  infer_instance

/-- **A partly filled `*TxnResponse`**: its pointer, flag and list read-only, its elements `respOpPart`, its
hidden fields in `pbMsg` (no unknown fields), and its header at `h`, the ids owned (`hdrLent` at fraction `1`:
the gRPC layer's `header.fill` writes them). -/
def txnRespPart (l : Loc) (h : HdrC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ (∃ (ph : Loc) (ok : Bool) (sl : GoSlice) (ps : List Loc),
      l.[etcdserverpb.TxnResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ ok ∗
      l.[etcdserverpb.TxnResponse, go!"Responses"] ↦□ sl ∗ sl ↦*□ ps ∗
      ([∗list] p ∈ ps, respOpPart p) ∗ hdrLent ph (DFrac.own 1) DFrac.discard h) ∗
    pbMsg etcdserverpb.TxnResponse l [])

/-- A range not answered yet is no frozen content of protobuf's `ResponseOp`. -/
theorem respOpRangeNil_cells (l : Loc) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.ResponseOp l [] n ⊢ respOpRangeNil l -∗ False := by
  rw [pbCells_respOp]
  unfold respOpCells respOpRangeNil
  iintro ⟨%c, ⟨%iv, #HR, #HO⟩, -⟩ ⟨-, ⟨%w, #HR2, -, #HW⟩, -⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR2
  subst e
  rcases c with ⟨_ | (r | r | r | t), u⟩
  · simp only [respOpUFz]; icases HO with %h; cases h
  · simp only [respOpUFz, rangeRespFz]; icases HO with ⟨%w', %q, %h, #HQ, %Hq, -⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) h.1
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HQ
    exact absurd e.symm Hq
  · simp only [respOpUFz]; icases HO with ⟨%w', %q, %h, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) h.1; respOp_ty_absurd hT
  · simp only [respOpUFz]; icases HO with ⟨%w', %q, %h, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) h.1; respOp_ty_absurd hT
  · simp only [respOpUFz]; icases HO with ⟨%w', %q, %h, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) h.1; respOp_ty_absurd hT

/-- A reply whose header's ids are owned is no frozen content of protobuf's `TxnResponse`. -/
theorem txnRespPart_cells (l : Loc) (h : HdrC) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.TxnResponse l [] n ⊢ txnRespPart l h -∗ False := by
  rw [pbCells_txnResp]
  unfold txnRespCells txnRespPart hdrLent hdrFieldsQ
  iintro ⟨%t, ⟨%ph, %s3, %ps3, #HH, #Hh, -⟩, -⟩
    ⟨-, ⟨%ph', %ok, %sl, %ps, #HH', -, -, -, -, %Hn, ⟨H1, -⟩, -⟩, -⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
  subst e
  cases t.header with
  | none => simp only [optHdrFz]; icases Hh with %h0; exact absurd h0 Hn
  | some hd =>
    simp only [optHdrFz]
    unfold hdrFz hdrCells hdrFields
    icases Hh with ⟨-, ⟨#H1', -⟩, -⟩
    iapply typedPointsto_own_discard_false (by decide) _ _ _ $$ [$H1 $H1']

/-- **A store into the size cache of a value its flag cannot have been set for.** -/
theorem pbCacheSt_store_unflagged (T : Type) [PbLevelCells GF T] (l : Loc) (uf : List w8) (γ : GName)
    (sc v : w32) (o : Option Nat) (R : IProp GF) (hR : ∀ n, pbCells (GF := GF) T l uf n ⊢ R -∗ False) :
    pbCacheSt (GF := GF) T l uf γ sc o ⊢ R -∗ pbCacheSt T l uf γ v none ∗ R := by
  cases o with
  | none =>
    rw [show pbCacheSt (GF := GF) T l uf γ sc none = pbCacheSt T l uf γ v none from rfl]
    iintro Ho HR; iframe Ho HR
  | some n =>
    rw [show pbCacheSt (GF := GF) T l uf γ sc (some n) =
      iprop(dghostVar γ DFrac.discard (some n) ∗ ⌜sc = cacheStore n ∧ n < 2 ^ 63⌝ ∗
        pbCells T l uf n) from rfl]
    iintro ⟨-, -, Hc⟩ HR
    iexfalso
    iapply hR n $$ Hc HR

end defs

end EtcdPb

end EtcdGrove
end Perennial
