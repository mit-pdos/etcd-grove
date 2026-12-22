/-
Lean-first (no Rocq counterpart).

# The kv client machine's update: the far side's `lin` (kv scw, #84, 2026-12-06)

`kvremote.Node`'s operation is `txnwork.Call` through a clientv3 client; a slot's update for the wire
input `x` is remote's `slotUpd (kvR G (kvSys γk) kvEop) x Φ`. Here, per kind of input `Gen` returns,
that update is turned into the atomic update the call of that kind hands etcd's client
(`callPut`/`callDel`'s `AU` on `etcdKV γk`), and the call's result back into `Φ` of a store output:

- **The far side's state** `kvSysT γk T st`: the cluster's KV state `σ` (the half `etcdKV γk σ`), with
  `st = gstOf σ` (txnwork's refinement, `Refine.lean`), and an extension `T σ` the deployment keeps, which
  a write's commit steps by a law (`T σ ∗ ⌜kvRoom σ⌝ ==∗ T (srvStep x σ)`): the cache workload's change
  list (B1, kvscw lead, 2026-12-06); `kvSys γk` is `kvSysT` with none. **The mask** `kvEop`: the server's invariants
  the call's update may have open (`(⊤ \ srvRaftN) \ kvN`, `kvEop_mask`).
- **A write** (a put, a delete, a writing transaction `txnPlain` admits; `lin_writeAu`, `lin_opAu`): `lin`
  is opened at the state `gstOf σ` and committed at the server's step of `opOfM x` (the model's,
  `opOfM_state`; the extension stepped by its law), `kvGood` kept (`mrunL_kvGood`); its answers are chosen
  after the commit (`nodeRQ`: `ansFor` at `gstOf σ`, persistent).
- **A read** (a range, a read-only transaction; `lin_readAu`): `lin` is opened and committed at `gstOf σ`,
  unchanged, its answers chosen after the commit (`nodeRQ`, as `callRange`'s `□ Q σ`).
- **A transaction the handler's check refuses** (`lin_stay`): no client update fires; the node fires `lin`
  itself, at some good state (the model leaves every state).
- **The answer** (`node_answer`): a reply the model allows at the update's state (`outOkAt`), of `call`'s
  shape (`outShape`), is a store output (it fits a slice, `outBytes_lt`) that `ansFor` answers.
- **A writing transaction with a keep-lease put** is not here (P5: `NodeKeep.lean`).
(Rewritten 2026-12-06, kvscw-tw22: until then a write's commit took the model's output as its answer, `nodeQ`.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Store
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.ReplyBound
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnWire
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ApplySteps

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove EtcdGrove.etcd_txnlin
open go_etcd_io.etcd.server.v3.etcdserver mvcc
open github_com.mit_pdos.etcd_grove.examples.lib.remote Net

/-! ## The mask -/

/-- **The far side's mask**: the server's invariants a call's update may have open. -/
def kvEop : CoPset := ↑srvRaftN ∪ ↑kvN

theorem kvEop_mask : (⊤ \ kvEop : CoPset) = (⊤ \ ↑srvRaftN) \ ↑kvN := by
  apply CoPset.ext
  intro p
  simp only [kvEop, CoPset.in_diff, CoPset.in_union, not_or, and_assoc]

/-! ## Pure facts of a put's and a delete's step -/

section pure
variable [GooseExts]

/-- **The server's step for the input `x`** (the state a call of `x` leaves when its update fires and
writes): `call`'s operation `opOfM x` (a put's, a delete's, a transaction's); a read leaves the state.
The extension's law (`Node.specT`) is stated over it. -/
def srvStep (x : InM) (σ : KVState) : KVState :=
  if x.kind = W64 0 then σ else kvOpStep (opOfM x) σ

theorem srvStep_put (x : InM) (hk : x.kind = W64 1) (σ : KVState) :
    srvStep x σ = kvOpStep (.put (putWireOf (opPutModel x.key x.val (putOptsM x.ign)))) σ := by
  simp [srvStep, opOfM, hk]

theorem srvStep_del (x : InM) (hk : x.kind = W64 2) (σ : KVState) :
    srvStep x σ = kvOpStep (.deleteRange (delW x.key x.end_)) σ := by
  simp [srvStep, opOfM, hk]

end pure

/-! ## The far side's state -/

section sys
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]

/-- **The far side's state, extended** (see the file header): the cluster's KV state `σ`, abstracted by
`gstOf`, with an extension `T σ` of it that the deployment keeps (the cache workload's change list; the kv
workload's is nothing, `kvSys`); at the global ghost state (a machine's boot share names it). No lease is
granted and every key-value has lease `0` (invariant `lease-zero`, SCW 11: the kv workload, the KV's only
writer, attaches none; txnwork's `LinkvOk.lz`, kept by `lz_step`). -/
def kvSysT (γk : KVNames) (T : KVState → IProp GF) (st : GSt) : IProp GF :=
  iprop(∃ σ : KVState, etcdKV (Gg := Gg) γk σ ∗ T σ ∗ ⌜gstOf σ = st ∧ (σ.leases = [] ∧ leaseZ σ.kvs)⌝)

instance kvSysT_timeless (γk : KVNames) (T : KVState → IProp GF) [hT : ∀ σ, Timeless (T σ)]
    (st : GSt) : Timeless (kvSysT (Gg := Gg) γk T st) := by
  unfold kvSysT etcdKV; infer_instance

/-- **The far side's state** (see the file header): `kvSysT` with no extension. -/
abbrev kvSys (γk : KVNames) : GSt → IProp GF := kvSysT (Gg := Gg) γk (fun _ => iprop(True))

instance kvSys_timeless (γk : KVNames) (st : GSt) : Timeless (kvSys (Gg := Gg) γk st) := by
  unfold kvSys kvSysT etcdKV; infer_instance

end sys

/-! ## The far side's updates -/

section upd
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable {G : InM → Prop}

/-- **A call's result** (see the file header): the answers `lin` allows at `gstOf σ` (`ansFor`, chosen
after the commit), which is good, of lease-`0` key-values (`leaseZ`) (persistent). -/
def nodeRQ (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF) (σ : KVState) :
    IProp GF :=
  iprop(ansFor (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x (gstOf σ) Φ ∗
    ⌜kvGood (gstOf σ) ∧ leaseZ σ.kvs⌝)

instance nodeRQ_persistent (γk : KVNames) (T : KVState → IProp GF) (x : VIn G)
    (Φ : VOut → IProp GF) (σ : KVState) : Persistent (nodeRQ γk T x Φ σ) := by
  unfold nodeRQ; infer_instance

/-- **A write's update** (see the file header): `lin` is opened at `gstOf σ` and committed at the server's
step `step σ`, which is the model's (`hstep`) and which the extension follows (`hT`); its answers are
chosen after the commit (`nodeRQ`). -/
theorem lin_writeAu (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF)
    (step : KVState → KVState)
    (hstep : ∀ σ, kvGood (gstOf σ) → leaseZ σ.kvs → (mrunL x.1 (gstOf σ)).1 = gstOf (step σ))
    (hlz : ∀ σ, σ.leases = [] ∧ leaseZ σ.kvs → (step σ).leases = [] ∧ leaseZ (step σ).kvs)
    (hT : ∀ σ, T σ ∗ ⌜kvRoom σ⌝ ⊢ |==> T (step σ)) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x Φ ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (step σ) ∗ ⌜kvRoom σ⌝, COMM nodeRQ γk T x Φ σ }> := by
  unfold lin
  simp only [kvR]
  rw [kvEop_mask]
  iintro HL
  iauintro
  unfold atomic_acc
  ihave HL := aupd_aacc $$ HL
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imod HL with ⟨%st, ⟨Hs, %hg⟩, HL⟩
  iunfold kvSysT at Hs
  icases Hs with ⟨%σ, Hσ, HT, %hstl⟩
  obtain ⟨hst, hl⟩ := hstl
  subst hst
  imodintro
  iexists σ
  iframe Hσ
  isplit
  · -- abort: `lin` aborts
    iintro Hσ
    icases HL with ⟨HL, -⟩
    iapply HL
    isplitl [Hσ HT]
    · iunfold kvSysT
      iexists σ
      iframe Hσ HT
      ipureintro; exact ⟨rfl, hl⟩
    · ipureintro; exact hg
  · -- commit: `lin` commits at the server's step; its answers are chosen later
    iintro ⟨Hσ, %hroom⟩
    icases HL with ⟨-, HL⟩
    have hs := hstep σ hg hl.2
    have hg' : kvGood (mrunL x.1 (gstOf σ)).1 := mrunL_kvGood x.1 x.2.1 _ hg
    imod (hT σ) $$ [HT] with HT
    · iframe HT; ipureintro; exact hroom
    imod HL $$ [Hσ HT] with #HA
    · isplitl [Hσ HT]
      · iunfold kvSysT
        iexists (step σ)
        iframe Hσ HT
        ipureintro; exact ⟨hs.symm, hlz σ hl⟩
      · ipureintro; exact hg'
    imodintro
    iunfold nodeRQ
    simp only [kvR]
    iframe HA
    ipureintro; exact ⟨hg, hl.2⟩

/-- **A write's update, by its operation** (a put, a delete, a transaction the handler's check does not
refuse): `call`'s `kvOpAu1` of `opOfM`, the server's step `srvStep` (which the extension follows). -/
theorem lin_opAu (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF)
    (hk0 : x.1.kind ≠ W64 0) (hr : x.1.kind = W64 3 → client.txnRefusal (txW x.1) = none)
    (hT : ∀ σ, T σ ∗ ⌜kvRoom σ⌝ ⊢ |==> T (srvStep x.1 σ)) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x Φ ⊢
      kvOpAu1 γk (opOfM x.1) (nodeRQ γk T x Φ) := by
  unfold kvOpAu1 kvAu1
  refine lin_writeAu γk T x Φ (kvOpStep (opOfM x.1))
    (fun σ hg hl => (opOfM_state x.1 x.2.1 hk0 hr σ hg.1 hl).symm)
    (fun σ h => lz_step _ (opOfM_isKV x.1) σ h) (fun σ => ?_)
  have h := hT σ
  unfold srvStep at h
  rw [if_neg hk0] at h
  exact h

/-- A range `Gen` returns is a read of the store. -/
theorem isWriteK_range (x : VIn G) (hk : x.1.kind = W64 0) : isWriteK x.1 = false := by
  have hw : WorkIn x.1 := x.2.1.1.2.2.2.2.2.1
  simp [isWriteK, hk, hw]

/-- **A read's update** (see the file header): `lin` is opened at `gstOf σ` and committed there (a read
does not step the store: `mrunL_read`), its answers chosen after the commit (`nodeRQ`): `callRange`'s
update and a read-only transaction's, at the read `x` describes. -/
theorem lin_readAu (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF)
    (hrd : isWriteK x.1 = false) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x Φ ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ nodeRQ γk T x Φ σ }> := by
  unfold lin
  simp only [kvR]
  rw [kvEop_mask]
  iintro HL
  iauintro
  unfold atomic_acc
  ihave HL := aupd_aacc $$ HL
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imod HL with ⟨%st, ⟨Hs, %hg⟩, HL⟩
  iunfold kvSysT at Hs
  icases Hs with ⟨%σ, Hσ, HT, %hstl⟩
  obtain ⟨hst, hl⟩ := hstl
  subst hst
  imodintro
  iexists σ
  iframe Hσ
  isplit
  · -- abort: `lin` aborts
    iintro Hσ
    icases HL with ⟨HL, -⟩
    iapply HL
    isplitl [Hσ HT]
    · iunfold kvSysT
      iexists σ
      iframe Hσ HT
      ipureintro; exact ⟨rfl, hl⟩
    · ipureintro; exact hg
  · -- commit: `lin` commits at `gstOf σ`, unchanged; its answers are chosen later
    iintro ⟨Hσ, %-⟩
    icases HL with ⟨-, HL⟩
    have hs : (kvB.step x.1 (gstOf σ)).1 = gstOf σ := mrunL_read x.1 _ hrd
    imod HL $$ [Hσ HT] with #HA
    · rw [hs]
      isplitl [Hσ HT]
      · iunfold kvSysT
        iexists σ
        iframe Hσ HT
        ipureintro; exact ⟨rfl, hl⟩
      · ipureintro; exact hg
    imodintro
    imodintro
    iunfold nodeRQ
    simp only [kvR]
    iframe HA
    ipureintro; exact ⟨hg, hl.2⟩

/-- **An input that leaves every store** (a transaction the handler's check refuses): `lin` fired by the
node itself, at some good state `st` (no client update fires for it). -/
theorem lin_stay (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF)
    (hst : ∀ st, (mrunL x.1 st).1 = st) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x Φ ⊢
      |={⊤ \ (kvR (GF := GF) G (kvSysT γk T) kvEop).Eop}=> ∃ st,
        ansFor (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x st Φ ∗ ⌜kvGood st⌝ := by
  iintro HL
  ihave HL := lin_acc (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x Φ $$ HL
  imod HL with ⟨%st, Hs, HL⟩
  icases HL with ⟨-, HL⟩
  have hs : ((kvR (GF := GF) G (kvSysT γk T) kvEop).B.step
      ((kvR (GF := GF) G (kvSysT γk T) kvEop).mi x) st).1 = st := hst st
  isimp only [kvR] at Hs
  icases Hs with ⟨Hs, %hg⟩
  imod HL $$ [Hs] with #HA
  · rw [hs]
    simp only [kvR]
    iframe Hs
    ipureintro; exact hg
  imodintro
  iexists st
  iframe HA
  ipureintro; exact hg

/-- **A call's answer**: `ansFor` at a good `st`, and a reply `ym` the model allows there with `call`'s
shape, give `Φ` of a store output (`ym` fits a slice: `outBytes_lt`) that the reply's value describes. -/
theorem node_answer (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF)
    (st : GSt) (y : Output) (ym : OutM) (hg : kvGood st) (ho : outOkAt x.1 st ym)
    (hs : outShape x.1 ym) :
    ansFor (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x st Φ -∗ outOwn y ym -∗
      |={⊤}=> ∃ o, (kvR (GF := GF) G (kvSysT γk T) kvEop).ovAt (boxOut y) o ∗ Φ o := by
  have herr : ym.err = false := by
    unfold outOkAt outEqualL at ho
    by_cases h : ym.err = true
    · rw [if_pos (Or.inl h)] at ho; cases ho
    · simpa using h
  let o : VOut := ⟨ym, herr, outBytes_lt x.1 x.2.1 st hg ym ho hs⟩
  iintro #HA #Hy
  iapply fupd_mask_mono (E1 := ⊤ \ (kvR (GF := GF) G (kvSysT γk T) kvEop).Eop) CoPset.subseteq_top
  iunfold ansFor at HA
  icases HA with #HA
  imod HA $$ %o %ho with HΦ
  imodintro
  iexists o
  iframe HΦ
  simp only [kvR]
  iexists y
  iframe Hy
  ipureintro; rfl

end upd

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
