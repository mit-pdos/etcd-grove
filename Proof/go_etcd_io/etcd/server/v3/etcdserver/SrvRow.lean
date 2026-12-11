/-
**The server's row of a backend** (`notes/etcd-dist-d6.md` §13.10.4, as built after §13.12.1's G2; d6 step a2,
2026-12-08): the caller's `Ir` the server is to give `bootstrap` (`metaTMR`'s row, held in the batch lock's invariant
`batchLockInv … (metaTMR … (Ir γB))`, which no save reads: the hooks frame it), so that the commit certificate's law
(`kbIcLaw_srvICF`, step a3) finds in `Pk` what it reads with no step:

- pending: half of the backend's flag `γp bk` at `false` (the server keeps the other half), from the backend's open
  until the server publishes it (the boot backend at its first `writes_done`, 13.10.4);
- published: the flag at `true` for good, the late slot published at the names `nm` (`latePub`), the row's quarter
  of the store's share (`srvShareQ`, decision (i) of `d6-2b-3b4-plan.md` §7 A: `mvccImage_commitE.law` needs a
  share in hand, and the share invariant's quarter is only under a later there), and, persistent, the store
  invariant and the share invariant (`srvImgIr`).

Not timeless (the share, the invariants): `Ir` need not be (no `Timeless` premise on it, in the boot contracts or
the backend's lock; the lock's `Pk` is generic). Untrusted and server-internal: none of these names is in an
axiom's text (the four `bootstrap.wp_proof*` are stated over any `Ir`). Nothing passes `Ir := srvRow …` yet (every
server instantiation is `fun _ => iprop(True)`; step a5 passes it). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLink
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreApi

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- (B3, d6 §13.10.4's `srvImgIr` as built after G2: no retire token) **The persistent part of a published backend
`bk`'s row**: the published names agree with the read names `γr` (the KV model's, the raft log's start), the store
invariant at the published mirror `nm.γs`, and the backend's share invariant (at its lend token `γl`), held
directly, with no invariant around them, so that the law reads them with no step. -/
def srvImgIr (nm : SrvLate) (kv : GoInterface) (γm : mvcc.api.MvccName) (γr : ReadNames) (on : Bool)
    (bk : mvcc.KBReal) (γl : GName) : IProp GF :=
  iprop(⌜γr.kv = nm.γk ∧ γr.raft.pre = nm.pre ∧ γr.raft.ai0 = nm.ai0⌝ ∗
    srvApi.kvStoreInv kv γm γr on nm.γs ∗ inv shareN (srvShare γm bk γl))

/-- (d4 4d R1, B4-R, 2026-12-11) **The read names of a row keyed by the request names `ρk`**: the raft log's names
`ρk`'s (its raft, boot prefix and start index), the KV names congruent to `ρk`'s (`kvCongr`: they agree on every field
the KV model, the compaction revision and the image's rest buckets read). At a first start `ρk` is the server's own
request names, at a restart the image's writer's (`compK`'s `n.ρo`), which `restartNames n.ρo ρ` relates to the
server's `ρ` exactly so: equal raft names, congruent KV names. -/
def rowNamesOk (ρk : ReqNames) (γr : ReadNames) : Prop :=
  γr.raft = ρk.rd.raft ∧ kvCongr ρk.rd.kv γr.kv

/-- **A published backend's row** (13.10.4's published arm, as built after G2, with the row's quarter of the share,
decision (i)): at some published names `nm`, store `kv`/`γm`, read names `γr` (d4 4d R1: keyed by `ρk`, `rowNamesOk`;
until then only `γr.raft.raft = γ`, the server's raft) and mode `on`, the late slot published, the row's quarter of
`bk`'s share (`srvShareQ`, at some batch-lock invariant: the self-reference to the `Pk` that holds the row broken),
and the persistent part. -/
def srvRowPub (ρk : ReqNames) (γw γl : GName) (bk : mvcc.KBReal) : IProp GF :=
  iprop(∃ (nm : SrvLate) (kv : GoInterface) (γm : mvcc.api.MvccName) (γr : ReadNames) (on : Bool),
    ⌜rowNamesOk ρk γr⌝ ∗ latePub γw nm ∗ srvShareQ γm bk ∗ □ srvImgIr nm kv γm γr on bk γl)

/-- (d6 §13.10.4) **The server's `Ir` for the backend `bk`**: pending (half of the backend's flag `γp bk` at
`false`; the server keeps the other half), or published (the flag at `true` for good, and the published row). A
Lean function from fresh names cannot be chosen in advance, so the boot backend takes one name `γp0`, allocated
before `bootstrap` (`fun _ => γp0`); a snapshot backend is opened through `HmetaSnap`'s `∀ Ir'`. -/
def srvRow (ρk : ReqNames) (γw γl : GName) (γp : mvcc.KBReal → GName) (bk : mvcc.KBReal) : IProp GF :=
  iprop(dghostVar (γp bk) (DFrac.own (1 : Qp).half) false ∨
    dghostVar (γp bk) DFrac.discard true ∗ srvRowPub ρk γw γl bk)

/-! ### The row's laws -/

/-- (d6 §13.10.4, before `bootstrap`) **The boot backend's flag**: `γp0` at `false`, whole; one half gives the row at
every backend (pending), the server keeps the other. -/
theorem srvRow_alloc (E : CoPset) (ρk : ReqNames) (γw γl : GName) :
    ⊢ |={E}=> ∃ γp0 : GName, dghostVar (GF := GF) γp0 (DFrac.own (1 : Qp).half) false ∗
      ∀ bk : mvcc.KBReal, srvRow ρk γw γl (fun _ => γp0) bk := by
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γp0, H⟩
  icases (dghostVar_split (GF := GF) γp0 false (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)) $$ [H]
    with ⟨H1, H2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact H
  imodintro
  iexists γp0
  iframe H1
  iintro %bk
  iunfold srvRow
  ileft
  iexact H2

/-- (d6 §13.10.4, the boot backend's first `writes_done`) **The server publishes a backend's row**: with its half of
the flag at `false`, the row (pending: a published row is refuted by that half), the published slot, the row's
quarter of the share and the persistent part, the flag goes to `true` for good and the row to its published arm;
the server keeps the flag published. -/
theorem srvRow_publish (E : CoPset) (ρk : ReqNames) (γw γl : GName) (γp : mvcc.KBReal → GName) (bk : mvcc.KBReal)
    (nm : SrvLate) (kv : GoInterface) (γm : mvcc.api.MvccName) (γr : ReadNames) (on : Bool)
    (hγ : rowNamesOk ρk γr) :
    dghostVar (GF := GF) (γp bk) (DFrac.own (1 : Qp).half) false ∗ srvRow ρk γw γl γp bk ∗ latePub γw nm ∗
      srvShareQ γm bk ∗ □ srvImgIr nm kv γm γr on bk γl ⊢
      |={E}=> srvRow ρk γw γl γp bk ∗ dghostVar (γp bk) DFrac.discard true := by
  iintro ⟨Hs, Hr, #Hp, HrS, #Hi⟩
  iunfold srvRow at Hr
  icases Hr with (Hr | ⟨#Ht, -⟩)
  · imod dghostVar_update_halves true (γp bk) false false $$ Hs Hr with ⟨Hs, -⟩
    imod dghostVar_persist (γp bk) _ _ $$ Hs with #Ht
    imodintro
    iframe Ht
    iunfold srvRow
    iright
    iframe Ht
    iunfold srvRowPub
    iexists nm, kv, γm, γr, on
    iframe Hp HrS Hi
    ipureintro; exact hγ
  · iexfalso
    icombine Hs Ht gives %Hc
    obtain ⟨-, h⟩ := Hc
    exact absurd h (by decide)

/-- (d6 §13.10.4's law, step 3) **A published flag excludes the pending row**: with the flag at `true`, the row is
in its published arm. -/
theorem srvRow_pending_excl (ρk : ReqNames) (γw γl : GName) (γp : mvcc.KBReal → GName) (bk : mvcc.KBReal) :
    dghostVar (GF := GF) (γp bk) DFrac.discard true ∗ srvRow ρk γw γl γp bk ⊢ srvRowPub ρk γw γl bk := by
  iintro ⟨#Ht, Hr⟩
  iunfold srvRow at Hr
  icases Hr with (Hr | ⟨-, Hr⟩)
  · iexfalso
    icombine Ht Hr gives %Hc
    obtain ⟨-, h⟩ := Hc
    exact absurd h (by decide)
  · iexact Hr

end defs

end EtcdGrove
end Perennial
