/- Lean-first (no Rocq counterpart). I-L, I-B, I-F. **The born store's commit law at the server's real hook certificate**
(T3-open lead 7, 2026-12-13; W06's `hloan`, #92 7670811971: "data-r5 … deferring hooks certificate ownership to T3-open").

`SrvStore.install.law`'s commit conjunct, as data-r5 reshaped it (#92 7668588681, ledger (6) `7a1f999e354`), asks the
store for `kbIcMR … Hk` at every hook certificate `Hk` with `□ (∀ S, Hk S -∗ Hks γB S)`, `Hks` the store's choice. The
born store's law is codex-1's `cmtLastLawR_generation` at `generationHk` (the server's certificate `srvHk`, the
raft-term row `dsRt`, the rest image at index 0, and the store's own `batchGate`). Here the store's part leaves `Hks`:

* `batchGate` is the store's: at a snapshot install the born stage is closed (`bootClosed`, the restart store's `S`)
  or finalized, so `batchGate_closed`/`batchGate_finalize` give it at every data; `cmtLastLawR_bornClosed` takes it
  as `□ ∀ S, batchGate δ γB S` and needs only the server part `srvStoreHk` of the hook;
* the hook's retired arm (`openSeedHk = srvHk ∨ applyRetired`, `OpenSave.lean`'s finding) is discharged by codex-1's
  `writer_selected_commit` (the payload's share of the selected names, or the durable receipt `srvRetired`):
  `cmtLastLawR_bornReal` is the law at `Hk := srvStoreHk ∨ applyRetired`.

So `Hks γB := fun S => srvStoreHk … S ∨ applyRetired (γ.withPh (futPhys π0 γB))` is server vocabulary only: what the
hooks of the server that runs the install must certify. That is the hooks certificate; its open inputs are named in
`notes/STATUS.md` (T3-open lead 7): `srvHk` at the walk's link `srvLink` (the I-L fold, `lkCertW` at `srvLink`), and
`dsRt` (the saved raft term certified, keepfix (c) step 2: `srvCIP` carries no `srvRtCert`, and `ci_saveSpecC`'s
`hHk` sees only the stored index). Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentSelected

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. **The server's part of the generation's hook certificate** (`generationHk` without the store's `batchGate`):
I-L's certificate of the data the hook leaves (`srvHk`), its raft-term row (`dsRt` at no provenance), and at stored
index 0 its rest image. What the server's hooks must certify for a born store's commit. -/
def srvStoreHk (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data) : IProp GF :=
  iprop(srvHk γr k0 n0 P S ∗ dsRt γr.raft.raft.cl none S ∗
    ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝)

instance srvStoreHk_persistent (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data) :
    Persistent (srvStoreHk (GF := GF) γr k0 n0 P S) := by
  unfold srvStoreHk; infer_instance

end Perennial.EtcdGrove.etcd_dist.Skel
