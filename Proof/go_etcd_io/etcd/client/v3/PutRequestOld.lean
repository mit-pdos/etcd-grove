/-
What the change of `txn.putRequestIs` of 2026-12-23 asks of a supplier
(`notes/axiom-review/putrequest-cacheinv.md`): the form it had until then, `putRequestIsOld`, beside the current one.
Nothing imports this file.
-/
module
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RequestsIntro
@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace txn
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb
section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `putRequestIs` as it was until 2026-12-23 (lean 71f42a675e0), word for word. -/
def putRequestIsOld (p : Loc) (o : OpFull) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ (ksl vsl : GoSlice) (k v : GoString) (lease : w64) (pk iv il : Bool),
    structFieldRef etcdserverpb.PutRequest go!"Key" p ↦□ ksl ∗ ksl ↦*□ k ∗
    structFieldRef etcdserverpb.PutRequest go!"Value" p ↦□ vsl ∗ vsl ↦*□ v ∗
    structFieldRef etcdserverpb.PutRequest go!"Lease" p ↦□ lease ∗
    structFieldRef etcdserverpb.PutRequest go!"PrevKv" p ↦□ pk ∗
    structFieldRef etcdserverpb.PutRequest go!"IgnoreValue" p ↦□ iv ∗
    structFieldRef etcdserverpb.PutRequest go!"IgnoreLease" p ↦□ il ∗
    inv (nroot .@ "txn.putSizeCache")
      (∃ sc : w32, structFieldRef etcdserverpb.PutRequest go!"sizeCache" p ↦ sc) ∗
    ⌜o = putOpOf k v lease pk iv il⌝ ∗ ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝)

/-- What both forms share: not nil, the visible fields and their bytes, read-only, denoting `o`. -/
def putFieldsRo (p : Loc) (o : OpFull) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ (ksl vsl : GoSlice) (k v : GoString) (lease : w64) (pk iv il : Bool),
    structFieldRef etcdserverpb.PutRequest go!"Key" p ↦□ ksl ∗ ksl ↦*□ k ∗
    structFieldRef etcdserverpb.PutRequest go!"Value" p ↦□ vsl ∗ vsl ↦*□ v ∗
    structFieldRef etcdserverpb.PutRequest go!"Lease" p ↦□ lease ∗
    structFieldRef etcdserverpb.PutRequest go!"PrevKv" p ↦□ pk ∗
    structFieldRef etcdserverpb.PutRequest go!"IgnoreValue" p ↦□ iv ∗
    structFieldRef etcdserverpb.PutRequest go!"IgnoreLease" p ↦□ il ∗
    ⌜o = putOpOf k v lease pk iv il⌝ ∗ ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝)

/-- **Old**: the fields and the owned `sizeCache`. -/
theorem putRequestIsOld_of_cells (E : CoPset) (p : Loc) (o : OpFull) :
    putFieldsRo (GF := GF) p o ∗
      (∃ sc : w32, structFieldRef etcdserverpb.PutRequest go!"sizeCache" p ↦ sc) ⊢
      |={E}=> putRequestIsOld p o := by
  unfold putFieldsRo putRequestIsOld
  iintro ⟨⟨%hp, %ksl, %vsl, %k, %v, %lease, %pk, %iv, %il, #A, #B, #C, #D, #F, #G, #H, #I, %ho, %hk⟩, Hsc⟩
  imod inv_alloc (nroot .@ "txn.putSizeCache") E
    (iprop(∃ sc : w32, structFieldRef etcdserverpb.PutRequest go!"sizeCache" p ↦ sc)) $$ [Hsc] with #Hi
  · inext; iexact Hsc
  imodintro
  isplitr
  · ipureintro; exact hp
  iexists ksl, vsl, k, v, lease, pk, iv, il
  iframe A B C D F G H I Hi
  ipureintro; exact ⟨ho, hk⟩

/-- **New**: the same, and the owned `state` and the read-only unknown fields. -/
theorem putRequestIs_of_cells (E : CoPset) (p : Loc) (o : OpFull) :
    putFieldsRo (GF := GF) p o ∗
      (∃ sc : w32, structFieldRef etcdserverpb.PutRequest go!"sizeCache" p ↦ sc) ∗
      (∃ st : google_golang_org.protobuf.internal.impl.MessageState,
        structFieldRef etcdserverpb.PutRequest go!"state" p ↦ st) ∗
      (∃ uf : List w8, EtcdPb.pbUfRo etcdserverpb.PutRequest p uf) ⊢
      |={E}=> putRequestIs p o := by
  unfold putFieldsRo
  iintro ⟨⟨%hp, %ksl, %vsl, %k, %v, %lease, %pk, %iv, %il, #A, #B, #C, #D, #F, #G, #H, #I, %ho, %hk⟩,
    ⟨%sc, Hsc⟩, ⟨%st, Hst⟩, ⟨%uf, #U⟩⟩
  iapply (putRequestIs_alloc E p o ksl vsl k v lease pk iv il uf hp ho hk)
  iframe A B C D F G H I U
  iexists st, sc
  iframe Hst Hsc

/-- Each form gives back the shared part. -/
theorem putRequestIsOld_fields (p : Loc) (o : OpFull) : putRequestIsOld (GF := GF) p o ⊢ putFieldsRo p o := by
  unfold putFieldsRo putRequestIsOld
  iintro ⟨%hp, %ksl, %vsl, %k, %v, %lease, %pk, %iv, %il, #A, #B, #C, #D, #F, #G, #H, #I, -, %ho, %hk⟩
  isplitr
  · ipureintro; exact hp
  iexists ksl, vsl, k, v, lease, pk, iv, il
  iframe A B C D F G H I
  ipureintro; exact ⟨ho, hk⟩

theorem putRequestIs_fields (p : Loc) (o : OpFull) : putRequestIs (GF := GF) p o ⊢ putFieldsRo p o := by
  unfold putFieldsRo putRequestIs
  iintro ⟨%hp, %ksl, %vsl, %k, %v, %lease, %pk, %iv, %il, #A, #B, #C, #D, #F, #G, #H, #I, -, %ho, %hk⟩
  isplitr
  · ipureintro; exact hp
  iexists ksl, vsl, k, v, lease, pk, iv, il
  iframe A B C D F G H I
  ipureintro; exact ⟨ho, hk⟩

/-- The unknown fields are in the new form: the conjunct `putRequestIsU` adds is redundant. -/
theorem putRequestIsU_iff (p : Loc) (o : OpFull) :
    putRequestIsU (GF := GF) p o ⊣⊢ putRequestIs p o := by
  unfold putRequestIsU
  constructor
  · iintro ⟨#H, -⟩; iexact H
  · iintro #H
    iframe H
    iunfold putRequestIs at H
    icases H with ⟨-, %ksl, %vsl, %k, %v, %l, %pk, %iv, %il, -, -, -, -, -, -, -, -, ⟨%uf, -, #HU⟩, -⟩
    iexists uf; iexact HU

/-- **The two forms exclude each other** on one message: each owns its `sizeCache` in an invariant of its own name. So
neither implies the other. -/
theorem putRequestIsOld_new_false (p : Loc) (o o' : OpFull) :
    putRequestIsOld (GF := GF) p o ∗ putRequestIs p o' ⊢ |={⊤}=> False := by
  iintro ⟨#H1, #H⟩
  iunfold putRequestIsOld at H1
  icases H1 with ⟨-, %ksl', %vsl', %k', %v', %l', %pk', %iv', %il', -, -, -, -, -, -, -, -, #Hi1, -⟩
  iunfold putRequestIs at H
  icases H with ⟨-, %ksl, %vsl, %k, %v, %l, %pk, %iv, %il, -, -, -, -, -, -, -, -, ⟨%uf, ⟨%γ, #Hi2⟩, -⟩, -⟩
  iunfold pbCacheInv at Hi2
  iinv Hi1 with >Ha Hc1
  icases Ha with ⟨%s1, Ha⟩
  iinv Hi2 with >Hb Hc2
  all_goals (try (show (_ : CoPset) ⊆ _; unfold pbN; first | solve_ndisj | simp))
  icases Hb with ⟨%st, %s2, %oo, -, Hb, -⟩
  iexfalso
  iapply typedPointsto_own_false (by decide) _ _ _ _ $$ [$Ha $Hb]
end
section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [cl_sem : _root_.Perennial.go_etcd_io.etcd.client.v3.Assumptions]
/-- **A put decoded under the proved registration** (`pbPutRequestU`'s `recv`) satisfies the premise of the
table's Put row (`EtcdServer.Put.spec`: `putRequestIsU`; `apply.checkPutAuth.spec`: `putRequestIs`). -/
theorem recvU_supplies (r : Loc) (o : OpFull) :
    (pbPutRequestU (GF := GF)).recv r o ⊢ putRequestIsU r o ∗ putRequestIs r o := by
  refine (putReqRecvU_isU r o).trans ?_
  unfold putRequestIsU
  iintro ⟨#H, #U⟩
  iframe H U
end
end txn
end EtcdGrove
end Perennial
