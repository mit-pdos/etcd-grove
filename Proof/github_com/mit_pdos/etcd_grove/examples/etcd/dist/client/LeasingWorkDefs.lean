/-
The leasing workload's vocabulary (#102 item 14, `examples/etcd/dist/client/leasing.go`): its counters, a get's reply
as the workload reads it, what a reply tells of a leased key, and the check's transaction. Lean-first (no Rocq
counterpart).

A reply at revision `R` with the record `c` of the key `k` may come from etcd or from the leasing KV's cache. The cache
is right only while the lease record of `k` lives, so a reply tells `leasedAt pfx k R c`: *if* the lease record is there
at `R`, then `c` is `k`'s record. `leasedAt_stable` is what the workload's check rests on: with nobody else changing the
key meanwhile (`leaseQuiet`), the same holds at every later revision at which the record still is the same one.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseAdvance
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingGetLemmas
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseExact
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client leasing
open go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- The prefix of the leasing KVs' lease records (`leasePrefix`). -/
abbrev lwPfx : GoString := go!"le/"

/-- **The check's transaction** on the key `k`: its lease record and the key, read at one revision. -/
def lwCheckTxn (k : GoString) : TxnModel :=
  { cmps := [], thenOps := [.get (opGetModel (lwPfx ++ k) []), .get (opGetModel k [])], elseOps := [] }

theorem lwCheckTxn_run (k : GoString) (r : w64) (s : List EtcdKv) :
    (runTxn r s (lwCheckTxn k)).1 = true ∧ (runTxn r s (lwCheckTxn k)).2.1 = s ∧
      (runTxn r s (lwCheckTxn k)).2.2 =
        [.range (rangeSel s (opGetModel (lwPfx ++ k) [])) (rangeIn s (opGetModel (lwPfx ++ k) [])).length,
         .range (rangeSel s (opGetModel k [])) (rangeIn s (opGetModel k [])).length] ∧
      txnWrote (runTxn r s (lwCheckTxn k)).2.2 = false := by
  simp [runTxn, lwCheckTxn, TxnModel.branch, runOps, applyTxnOp, txnWrote, TxnOpResult.wrote]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## The counters: two arbitrary Go integers, for the result's note only -/

def leasingCountInv (cnt : Loc) : IProp GF :=
  iprop(∃ c h : w64, structFieldRef client.leasingCount go!"checked" cnt ↦ c ∗
    structFieldRef client.leasingCount go!"hits" cnt ↦ h)

theorem leasingCountInv_close (cnt : Loc) (c h : w64) :
    structFieldRef client.leasingCount go!"checked" cnt ↦ c ∗
      structFieldRef client.leasingCount go!"hits" cnt ↦ h ⊢ leasingCountInv (GF := GF) cnt := by
  iintro H
  iunfold leasingCountInv
  iexists c, h
  iexact H

variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- The counters' handle, shared by every loop. -/
def isLeasingCount (cnt : Loc) : IProp GF :=
  iprop(∃ γ, sync.isMutex γ (structFieldRef client.leasingCount go!"mu" cnt) (leasingCountInv cnt))

instance isLeasingCount_persistent (cnt : Loc) : Persistent (isLeasingCount (GF := GF) cnt) := by
  unfold isLeasingCount; infer_instance

theorem isLeasingCount_alloc (cnt : Loc) (E : CoPset) :
    cnt ↦ zero_val client.leasingCount ⊢ |={E}=> isLeasingCount (GF := GF) cnt := by
  iintro H
  iStructNamed H
  iunfold isLeasingCount
  iapply sync.init_Mutex (leasingCountInv cnt) E _ $$ mu
  inext
  let z := zero_val client.leasingCount
  iapply leasingCountInv_close cnt z.checked' z.hits'
  iframe

/-! ## A reply -/

/-- **A get's reply as the workload reads it** (persistent): its header's revision `R`, its key-values `kvs`. -/
def lwReply (resp : Loc) (R : w64) (kvs : List EtcdKv) : IProp GF :=
  iprop(∃ (hdr : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Header" resp ↦□ hdr ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" hdr ↦□ R ∗
    structFieldRef go_etcd_io.etcd.client.v3.GetResponse go!"Kvs" resp ↦□ sl ∗ sl ↦*□ ps ∗ kvPtrsAt ps kvs)

instance lwReply_persistent (resp : Loc) (R : w64) (kvs : List EtcdKv) :
    Persistent (lwReply (GF := GF) resp R kvs) := by
  unfold lwReply; infer_instance

/-- An owned key-value, frozen, as the workload reads it. -/
theorem kvValAt_of_own (c : CachedKv) :
    cachedKvOwn (GF := GF) c (DFrac.own 1) ⊢ |==> kvValAt c.p c.kv := by
  unfold cachedKvOwn kvValAt
  iintro ⟨-, H1, #H2, H3, H4, H5, H6, #H7, H8⟩
  ipersist H1
  ipersist H3
  ipersist H4
  ipersist H5
  ipersist H6
  ipersist H8
  imodintro
  iexists c.keySl, c.valSl
  iframe #

/-! ## What a reply tells of a leased key -/

section model
variable [EM : EtcdModel GF]

/-- **At `R`, if `k`'s lease record is there, `k`'s record is `c`** (persistent). -/
def leasedAt (pfx k : GoString) (R : w64) (c : Option EtcdKv) : IProp GF :=
  iprop(∃ s : List EtcdKv, □ etcdState R [] s ∗ ⌜∀ lv, kvOf s (pfx ++ k) = some lv → kvOf s k = c⌝)

instance leasedAt_persistent (pfx k : GoString) (R : w64) (c : Option EtcdKv) :
    Persistent (leasedAt (GF := GF) pfx k R c) := by
  unfold leasedAt; infer_instance

/-- An exact entry of the cache tells it at its header's revision. -/
theorem leasedAt_of_exact (pfx k : GoString) (w : LeaseVal) :
    entryExact (GF := GF) pfx k w ⊢ leasedAt pfx k w.hm.revision w.kv := by
  unfold entryExact leasedAt
  iintro ⟨%s, #Hs, %H⟩
  iexists s
  iframe Hs
  ipureintro; exact H.2.2

/-- A state etcd was in tells it of its own records. -/
theorem leasedAt_of_state (pfx k : GoString) (R : w64) (s : List EtcdKv) :
    □ etcdState (GF := GF) R [] s ⊢ leasedAt pfx k R (kvOf s k) := by
  unfold leasedAt
  iintro #Hs
  iexists s
  iframe Hs
  ipureintro; exact fun _ _ => rfl

/-- **What a reply told is true as long as the lease record lives**: at `n`, if the key was quiet since `R` and its
lease record was created by `R`, the key's record is the reply's. -/
theorem leasedAt_stable (pfx k : GoString) (R n : w64) (c : Option EtcdKv) (sn : List EtcdKv) (ln : EtcdKv)
    (hn : sint.Z R ≤ sint.Z n) (hl : kvOf sn (pfx ++ k) = some ln) (hc : sint.Z ln.createRev ≤ sint.Z R) :
    leasedAt (GF := GF) pfx k R c ∗ leaseQuiet pfx k R n ∗ □ etcdState n [] sn ⊢ ⌜kvOf sn k = c⌝ := by
  unfold leasedAt
  iintro ⟨⟨%s, #Hs, %Hex⟩, Hq, #Hn⟩
  ihave %H := leaseQuiet_stable pfx k R n s sn ln hn hl hc $$ [$Hq $Hs $Hn]
  ipureintro
  obtain ⟨⟨la, hla⟩, h⟩ := H
  rw [h]; exact Hex la hla

/-- **The client the check reads with**: its `KV` commits the check's transaction. -/
def lwReader (cl : Loc) (k : GoString) : IProp GF :=
  iprop(∃ kv : GoInterfaceOk, structFieldRef go_etcd_io.etcd.client.v3.Client go!"KV" cl ↦□ GoInterface.ok kv ∗
    isEtcdTxnKVOn kv [] (fun t => t = lwCheckTxn k))

instance lwReader_persistent (cl : Loc) (k : GoString) : Persistent (lwReader (GF := GF) cl k) := by
  unfold lwReader; infer_instance

end model

end defs

end etcd_dist_client
end EtcdGrove
end Perennial
