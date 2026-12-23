/-
**What the redacting stringer of a decoded raft request reads** (`InternalRaftStringer.String`,
`api/etcdserverpb/raft_internal_stringer.go:30-73`; as-warnof, 2026-12-23), from the predicates the server's warnings
carry (`internalRaftRequestFullIs`, `irrUfIs`): the header as `RequestHeader.String` takes it (`irrHeader_ro`), the put and
the transaction frozen, as `NewLoggablePutRequest` and `NewLoggableTxnRequest` take them (`irrPut_ro`, `irrTxn_ro`), and the
fields of the other redacted requests it formats itself.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RequestsW0
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrElim
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestHeader

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

namespace apply

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What `(*RequestHeader).String()` takes**: the header `h` nil, or its fields read-only and its unknown fields
read-only and well-formed, its `state` cell shared. -/
def headerStrOk (h : Loc) : IProp GF :=
  iprop(⌜h = null⌝ ∨ ∃ c : ReqHeaderC, reqHeaderCells h c ∗ pbLvRo etcdserverpb.RequestHeader h c.uf ∗
    ⌜ufWire reqHeaderSchema c.uf⌝)

instance headerStrOk_persistent (h : Loc) : Persistent (headerStrOk (GF := GF) h) := by
  unfold headerStrOk; infer_instance

/-- Two views of a message's unknown fields agree. -/
theorem pbUfRo_agreeW (T : Type) (l : Loc) (u1 u2 : List w8) :
    pbUfRo (GF := GF) T l u1 ⊢ pbUfRo T l u2 -∗ ⌜u1 = u2⌝ := by
  unfold pbUfRo
  iintro ⟨%s1, #A1, #A2⟩ ⟨%s2, #B1, #B2⟩
  ihave %h := typedPointsto_agree_wand _ _ _ _ _ $$ A1 B1
  subst h
  ihave %e := ownSlice_agree _ _ _ _ _ $$ A2 B2
  ipureintro; exact e

/-- **The header lemma**: a decoded request's header is as `RequestHeader.String` takes it. -/
theorem irrHeader_ro (p : Loc) (rq : IRRModel) :
    internalRaftRequestFullIs (GF := GF) p rq ∗ irrUfIs p rq ⊢
      ∃ h : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦□ h ∗ headerStrOk h := by
  unfold internalRaftRequestFullIs internalRaftRequestIs irrUfIs irrUfRo irrField irrUfField
  iintro ⟨⟨⟨-, -, ⟨%h, #Hh, #Hr⟩, -⟩, -⟩, %c, ⟨-, ⟨%h', #Hh', #Hu⟩, -⟩, -, %hc⟩
  obtain ⟨hv, -, rfl⟩ := hc
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hh Hh'
  subst e
  iexists h
  iframe Hh
  unfold headerStrOk
  have hw := irrUfValid_header hv
  revert hw
  dsimp only [irrOfC]
  generalize c.header = o
  intro hw
  cases o with
  | none => simp only [Option.map, optReqIs]; ileft; iexact Hr
  | some x =>
    simp only [Option.map, optReqIs, optUfRo, headerIs, headerOfC]
    icases Hr with ⟨-, #H1, #H2, #H3⟩
    iright
    iexists x
    iframe Hu
    isplitr
    · unfold reqHeaderCells reqHeaderFields
      iframe H1 H2 H3
    · ipureintro; exact hw x rfl _ (List.mem_singleton_self _)

/-- **A decoded request's put is frozen** (`putReqRoC`), if it has one. -/
theorem irrPut_ro (p : Loc) (rq : IRRModel) :
    internalRaftRequestFullIs (GF := GF) p rq ∗ irrUfIs p rq ⊢
      ∃ q : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Put" p ↦□ q ∗
        (⌜q = null⌝ ∨ ∃ c : PutReqC, putReqRoC q c) := by
  unfold internalRaftRequestFullIs internalRaftRequestIs irrUfIs irrUfRo irrField irrUfField
  iintro ⟨⟨⟨-, -, -, -, ⟨%q, #Hq, #Hr⟩, -⟩, -⟩, %c, ⟨-, -, -, ⟨%q', #Hq', #Hu⟩, -⟩, -, %hc⟩
  obtain ⟨hv, -, rfl⟩ := hc
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hq Hq'
  subst e
  iexists q
  iframe Hq
  have hw := irrUfValid_put hv
  revert hw
  dsimp only [irrOfC]
  generalize c.put = o
  intro hw
  cases o with
  | none => simp only [Option.map, optReqIs]; ileft; iexact Hr
  | some x =>
    have hu : ufWire putReqSchema x.uf := hw x rfl _ (List.mem_singleton_self _)
    simp only [Option.map, optReqIs, optUfRo, txn.putRequestIs]
    icases Hr with ⟨%Hnn, %ks, %vs, %k, %v, %lease, %pk, %iv, %il, #H1, #Hk, #H2, #Hv, #H3, #H4, #H5, #H6,
      ⟨%uf, #Hinv, #HU⟩, -, -⟩
    ihave #Hu' := pbLvRo_ufRo _ _ _ $$ Hu
    ihave %he := pbUfRo_agreeW _ _ _ _ $$ HU Hu'
    subst he
    iright
    iexists (⟨k, v, lease, pk, iv, il, x.uf⟩ : PutReqC)
    unfold putReqRoC putReqCells putReqFields
    isplitr
    · ipureintro; exact Hnn
    isplitr
    · iexists ks, vs
      iframe H1 H2 H3 H4 H5 H6 Hk Hv
    isplitr
    · unfold pbMsg pbCacheInv pbUfRo
      iframe Hinv HU
      ipureintro
      show ufWire (pbSchemaOf etcdserverpb.PutRequest.ty) _
      rw [pbSchemaOf_putReq]; exact ufWire_nilSchema hu
    ipureintro; exact hu

/-- **A decoded request's transaction is frozen**, and holds its model, if it has one. -/
theorem irrTxn_ro (p : Loc) (rq : IRRModel) :
    internalRaftRequestFullIs (GF := GF) p rq ∗ irrUfIs p rq ⊢
      ∃ q : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Txn" p ↦□ q ∗
        (⌜q = null⌝ ∨ ∃ (t : TxnModel) (c : TxnReqC), txn.txnRequestIs0 q t ∗ txnReqRoC q c) := by
  unfold internalRaftRequestFullIs internalRaftRequestIs irrUfIs irrTxnRo irrField irrUfField
  iintro ⟨⟨⟨-, -, -, -, -, -, ⟨%q, #Hq, #Hr⟩, -⟩, -⟩, %c, -, ⟨%q', #Hq', Hu⟩, %hc⟩
  obtain ⟨-, -, rfl⟩ := hc
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ Hq Hq'
  subst e
  iexists q
  iframe Hq
  dsimp only [irrOfC]
  generalize c.txn = o
  cases o with
  | none => simp only [Option.map, optReqIs]; ileft; iexact Hr
  | some x =>
    simp only [Option.map, optReqIs, optUfRo]
    ihave #H0 := txn.txnRequestIsW_is0 _ _ $$ Hr
    iright
    iexists _, x
    iframe H0 Hu

/-- **The other redacted requests' fields the stringer formats**: each request nil, or those fields read-only. -/
def irrRedactedIs (p : Loc) : IProp GF :=
  iprop((∃ q : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"LeaseGrant" p ↦□ q ∗
      (⌜q = null⌝ ∨ ∃ id ttl : w64, structFieldRef etcdserverpb.LeaseGrantRequest go!"ID" q ↦□ id ∗
        structFieldRef etcdserverpb.LeaseGrantRequest go!"TTL" q ↦□ ttl)) ∗
    (∃ q : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"LeaseRevoke" p ↦□ q ∗
      (⌜q = null⌝ ∨ ∃ id : w64, structFieldRef etcdserverpb.LeaseRevokeRequest go!"ID" q ↦□ id)) ∗
    (∃ q : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Authenticate" p ↦□ q ∗
      (⌜q = null⌝ ∨ ∃ n t : GoString, structFieldRef etcdserverpb.InternalAuthenticateRequest go!"Name" q ↦□ n ∗
        structFieldRef etcdserverpb.InternalAuthenticateRequest go!"SimpleToken" q ↦□ t)) ∗
    (∃ q : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"AuthUserAdd" p ↦□ q ∗
      (⌜q = null⌝ ∨ ∃ n : GoString, structFieldRef etcdserverpb.AuthUserAddRequest go!"Name" q ↦□ n)) ∗
    (∃ q : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"AuthUserChangePassword" p ↦□ q ∗
      (⌜q = null⌝ ∨ ∃ n : GoString,
        structFieldRef etcdserverpb.AuthUserChangePasswordRequest go!"Name" q ↦□ n)))

/-- A decoded request holds them. -/
theorem irrRedacted_of (p : Loc) (rq : IRRModel) :
    internalRaftRequestIs (GF := GF) p rq ⊢ irrRedactedIs p := by
  unfold internalRaftRequestIs irrRedactedIs irrField
  iintro ⟨-, -, -, -, -, -, -, -, ⟨%q1, #F1, #R1⟩, ⟨%q2, #F2, #R2⟩, -, -, -, -, -, -, -, ⟨%q3, #F3, #R3⟩,
    ⟨%q4, #F4, #R4⟩, -, -, ⟨%q5, #F5, #R5⟩, -⟩
  isplitr
  · iexists q1; iframe F1
    cases rq.leaseGrant with
    | none => simp only [optReqIs]; ileft; iexact R1
    | some g =>
      simp only [optReqIs, leaseGrantIs]
      icases R1 with ⟨-, #A, #B⟩
      iright; iexists _, _; iframe A B
  isplitr
  · iexists q2; iframe F2
    cases rq.leaseRevoke with
    | none => simp only [optReqIs]; ileft; iexact R2
    | some g =>
      simp only [optReqIs, leaseRevokeIs]
      icases R2 with ⟨-, #A⟩
      iright; iexists _; iframe A
  isplitr
  · iexists q3; iframe F3
    cases rq.authenticate with
    | none => simp only [optReqIs]; ileft; iexact R3
    | some g =>
      simp only [optReqIs, authenticateIs]
      icases R3 with ⟨-, #A, -, #B⟩
      iright; iexists _, _; iframe A B
  isplitr
  · iexists q4; iframe F4
    cases rq.authUserAdd with
    | none => simp only [optReqIs]; ileft; iexact R4
    | some g =>
      simp only [optReqIs, authUserAddIs]
      icases R4 with ⟨-, #A, -⟩
      iright; iexists _; iframe A
  · iexists q5; iframe F5
    cases rq.authUserChangePassword with
    | none => simp only [optReqIs]; ileft; iexact R5
    | some g =>
      simp only [optReqIs, authUserChangePasswordIs]
      icases R5 with ⟨-, #A, -⟩
      iright; iexists _; iframe A

end defs

end apply

end EtcdGrove
end Perennial
