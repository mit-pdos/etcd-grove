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
- **A put or a delete** (`lin_writeAu`, `lin_putAu`, `lin_delAu`): `lin` is opened at the state
  `gstOf σ` and committed at the server's step, then answered (`ansFor`) with the model's output
  there (the answer is determined: `outEqualL` accepts it against itself, `kvAns_plain`): the step is the model's
  (`mrunL_putIn`, `mrunL_delIn`), `kvGood` is kept (`mrunL_kvGood`). The result `nodeQ x Φ σ` holds
  `Φ` of that output; with the reply's `outOwn` it gives remote's answer (`nodeQ_out`).
- **A range** (kind 0, `lin_readAu`): `lin` is opened and committed at `gstOf σ`, unchanged (a read),
  and its answer is chosen after the commit (remote's `ansFor`, lintest's (A)): the result
  `nodeRQ γk x Φ σ` holds `ansFor` at `gstOf σ` (persistent, as `callRange`'s `□ Q σ`), which the reply,
  related to `σ` only in `callRange`'s post (`outOkAt`, relational), then answers.
- **A transaction** (kind 3) is not here (`callTxn`'s `txnUpd` arms, and the keep-lease puts: P5).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Store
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

/-- **A plain output**: not a failed call's, with no results and no key-values (a put's, a
delete's), and no operations to compare results by. -/
def PlainOut (x : InM) (st : GSt) : Prop :=
  (mrunL x st).2.1.err = false ∧ (mrunL x st).2.1.res = [] ∧ (mrunL x st).2.1.kvs = [] ∧
    (mrunL x st).2.2 = []

theorem outputBytes_plain (o : OutM) (h1 : o.res = []) (h2 : o.kvs = []) :
    (outputBytes o).length < 2 ^ 63 := by
  simp [outputBytes, kvsBytes, encU64_length, encBool, h1, h2]

/-- A plain output as a `VOut`. -/
def plainV (x : InM) (st : GSt) (h : PlainOut x st) : VOut :=
  ⟨(mrunL x st).2.1, h.1, outputBytes_plain _ h.2.1 h.2.2.1⟩

/-- **A put's or a delete's output is its own answer** (`outEqualL` accepts it against itself). -/
theorem kvAns_plain (x : InM) (st : GSt) (h : PlainOut x st)
    (hk : x.kind = W64 1 ∨ x.kind = W64 2) : kvAns x st (plainV x st h) := by
  unfold kvAns plainV outEqualL
  have he := h.1
  rcases hk with hk | hk
  · simp [he, hk]
  · simp [he, hk]

/-- A put's step, at `gstOf σ`. -/
theorem putIn_step (x : InM) (hk : x.kind = W64 1) (hx : GenIn x) (σ : KVState) :
    (mrunL x (gstOf σ)).1 =
        gstOf (kvOpStep (.put (putWireOf (opPutModel x.key x.val (putOptsM x.ign)))) σ) ∧
      PlainOut x (gstOf σ) := by
  obtain ⟨⟨-, -, -, hp, -⟩, -⟩ := hx
  obtain ⟨-, h0, h4, -⟩ := hp hk
  rw [PlainOut, mrunL_putIn_kind _ _ hk, mrunL_putIn σ _ _ _ ⟨h0, h4⟩]
  refine ⟨rfl, ?_⟩
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- A delete's step, at `gstOf σ` (a good store). -/
theorem delIn_step (x : InM) (hk : x.kind = W64 2) (hx : GenIn x) (σ : KVState)
    (hg : GoodSt (gstOf σ)) :
    (mrunL x (gstOf σ)).1 = gstOf (kvOpStep (.deleteRange (delW x.key x.end_)) σ) ∧
      PlainOut x (gstOf σ) := by
  obtain ⟨⟨-, -, -, -, hd, -⟩, -⟩ := hx
  obtain ⟨hkey, -⟩ := hd hk
  rw [PlainOut, mrunL_delIn_kind _ _ hk, mrunL_delIn σ _ _ (wks_ne _ hkey) (goodSt_len σ hg)]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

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
workload's is nothing, `kvSys`); at the global ghost state (a machine's boot share names it). -/
def kvSysT (γk : KVNames) (T : KVState → IProp GF) (st : GSt) : IProp GF :=
  iprop(∃ σ : KVState, etcdKV (Gg := Gg) γk σ ∗ T σ ∗ ⌜gstOf σ = st⌝)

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

/-- **A write's result** (see the file header): `Φ` of the model's output at `gstOf σ`, which is
good. -/
def nodeQ (x : VIn G) (Φ : VOut → IProp GF) (σ : KVState) : IProp GF :=
  iprop(∃ o : VOut, ⌜o.1 = (mrunL x.1 (gstOf σ)).2.1 ∧ kvGood (gstOf σ)⌝ ∗ Φ o)

/-- **A put's or a delete's update** (see the file header), at the server's step `step`, which is the
model's (`hstep`) with a plain output. -/
theorem lin_writeAu (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF)
    (step : KVState → KVState)
    (hk : x.1.kind = W64 1 ∨ x.1.kind = W64 2)
    (hstep : ∀ σ, kvGood (gstOf σ) →
      (mrunL x.1 (gstOf σ)).1 = gstOf (step σ) ∧ PlainOut x.1 (gstOf σ))
    (hT : ∀ σ, T σ ∗ ⌜kvRoom σ⌝ ⊢ |==> T (step σ)) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x Φ ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (step σ) ∗ ⌜kvRoom σ⌝, COMM nodeQ x Φ σ }> := by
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
  icases Hs with ⟨%σ, Hσ, HT, %hst⟩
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
      ipureintro; rfl
    · ipureintro; exact hg
  · -- commit: `lin` commits at the server's step, then answers the model's output
    iintro ⟨Hσ, %hroom⟩
    icases HL with ⟨-, HL⟩
    obtain ⟨hs, hp⟩ := hstep σ hg
    have hg' : kvGood (mrunL x.1 (gstOf σ)).1 := mrunL_kvGood x.1 x.2.1 _ hg
    imod (hT σ) $$ [HT] with HT
    · iframe HT; ipureintro; exact hroom
    imod HL $$ [Hσ HT] with #HA
    · isplitl [Hσ HT]
      · iunfold kvSysT
        iexists (step σ)
        iframe Hσ HT
        ipureintro; exact hs.symm
      · ipureintro; exact hg'
    iunfold ansFor at HA
    icases HA with #HA
    dsimp only
    rw [kvEop_mask]
    imod HA $$ %(plainV x.1 (gstOf σ) hp) %(kvAns_plain x.1 _ hp hk) with HΦ
    imodintro
    iunfold nodeQ
    iexists (plainV x.1 (gstOf σ) hp)
    iframe HΦ
    ipureintro; exact ⟨rfl, hg⟩

/-- **A put's update**: `callPut`'s, at the put `x` describes. -/
theorem lin_putAu (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF)
    (hk : x.1.kind = W64 1) (hT : ∀ σ, T σ ∗ ⌜kvRoom σ⌝ ⊢ |==> T (srvStep x.1 σ)) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x Φ ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (kvOpStep (.put (putWireOf (opPutModel x.1.key x.1.val (putOptsM x.1.ign)))) σ) ∗
          ⌜kvRoom σ⌝, COMM nodeQ x Φ σ }> :=
  lin_writeAu γk T x Φ _ (Or.inl hk) (fun σ _ => putIn_step x.1 hk x.2.1 σ)
    (fun σ => by have h := hT σ; rw [srvStep_put x.1 hk] at h; exact h)

/-- **A delete's update**: `callDel`'s, at the delete `x` describes. -/
theorem lin_delAu (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF)
    (hk : x.1.kind = W64 2) (hT : ∀ σ, T σ ∗ ⌜kvRoom σ⌝ ⊢ |==> T (srvStep x.1 σ)) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x Φ ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk (kvOpStep (.deleteRange (delW x.1.key x.1.end_)) σ) ∗ ⌜kvRoom σ⌝,
          COMM nodeQ x Φ σ }> :=
  lin_writeAu γk T x Φ _ (Or.inr hk) (fun σ hg => delIn_step x.1 hk x.2.1 σ hg.1)
    (fun σ => by have h := hT σ; rw [srvStep_del x.1 hk] at h; exact h)

/-- **A range's result** (see the file header): the answers `lin` allows at `gstOf σ` (`ansFor`, chosen
after the commit), which is good (persistent). -/
def nodeRQ (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF) (σ : KVState) :
    IProp GF :=
  iprop(ansFor (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x (gstOf σ) Φ ∗
    ⌜kvGood (gstOf σ)⌝)

instance nodeRQ_persistent (γk : KVNames) (T : KVState → IProp GF) (x : VIn G)
    (Φ : VOut → IProp GF) (σ : KVState) : Persistent (nodeRQ γk T x Φ σ) := by
  unfold nodeRQ; infer_instance

/-- A range `Gen` returns is a read of the store. -/
theorem isWriteK_range (x : VIn G) (hk : x.1.kind = W64 0) : isWriteK x.1 = false := by
  have hw : WorkIn x.1 := x.2.1.1.2.2.2.2.2.1
  simp [isWriteK, hk, hw]

/-- **A range's update** (see the file header): `lin` is opened at `gstOf σ` and committed there (a read
does not step the store: `mrunL_read`), its answers chosen after the commit (`nodeRQ`): `callRange`'s
update, at the range `x` describes. -/
theorem lin_readAu (γk : KVNames) (T : KVState → IProp GF) (x : VIn G) (Φ : VOut → IProp GF)
    (hk : x.1.kind = W64 0) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (kvSysT γk T) kvEop) x Φ ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ nodeRQ γk T x Φ σ }> := by
  have hrd := isWriteK_range x hk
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
  icases Hs with ⟨%σ, Hσ, HT, %hst⟩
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
      ipureintro; rfl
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
        ipureintro; rfl
      · ipureintro; exact hg
    imodintro
    imodintro
    iunfold nodeRQ
    simp only [kvR]
    iframe HA
    ipureintro; exact hg

/-- **A write's result, with the reply, is remote's answer**: `Φ` of a store output that the reply's
value describes, when the reply is the model's output at a good `gstOf σ` (`callPut`, `callDel`). -/
theorem nodeQ_out (Sys : GSt → IProp GF) (Eop : CoPset) (x : VIn G) (Φ : VOut → IProp GF)
    (σ : KVState) (y : Output) (ym : OutM) (hy : GoodSt (gstOf σ) → ym = (mrunL x.1 (gstOf σ)).2.1) :
    nodeQ x Φ σ -∗ outOwn y ym -∗
      ∃ o, (kvR (GF := GF) G Sys Eop).ovAt (boxOut y) o ∗ Φ o := by
  unfold nodeQ
  iintro ⟨%o, %ho, HΦ⟩ Hy
  obtain ⟨ho, hg⟩ := ho
  have hym : ym = o.1 := by rw [hy hg.1, ho]
  subst hym
  iexists o
  iframe HΦ
  simp only [kvR]
  iexists y
  iframe Hy
  ipureintro; rfl

end upd

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
