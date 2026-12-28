/- Lean-first (no Rocq counterpart).

**C10/C9: the WAL keep's crash law at the dist's real rows** (the instance of `walKeep_crashK`, `WalKeepK.lean`;
coordinator 2026-12-11: `RestW := walBornC…`, `ProtoX := raftProtoX`, `□ sd 0`).

- `walKeep_crashK_born`: `walKeep_crash.spec (skelK cl) (SDK νk.sd)` at raft's live keep, with
  - `RestW := bornRestW h W' md m`: the next generation's closed representation of the born WAL at the kept prefix
    (`walBornC`, `WalBornCrash.lean`), at the state recomputed from it;
  - `Proto := raftProtoX cl id` (E1, `skel/RaftProto.lean`): raft's crashed durable state (`raftProtoX_of_crashW`:
    `raftDurAt` at a kept `Save`, raft's initial state at none);
  - the WAL store's part `WS := crashed -∗ |={⊤}=> bornResidue …`: what the store's crash leaves of a WAL whose history
    raft holds (`compCrash_walOpen`'s lent arm), on which `walRepR_born_crash` builds the callback raft's crash law runs.
- `srvSnapSd_zero`, `walReadsCommitted_of_WOk_srv`: at a restart, the dist's certificate of record `0` (the backend's
  floor `monoNatLbOwn γf 0`) and the slot's reads' facts at `sd := srvSnapSd γd γf` (C9's `rnDurK_allocH.law` premise).

Defs tier: lemmas over hypotheses, no proof of a Go function. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Crash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RaftProto
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RaftInitFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.etcd_dist.Skel (skelK raftProtoX raftDurAt raftProtoX_of_durAt)

section born
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What the WAL store's crash leaves of a WAL whose history raft holds** (`compCrash_walOpen`'s lent arm): the
crash view at the next generation's names `W'`, the lent marker, the next generation's lock token and the WAL
directory's call permission's half. -/
def bornResidue (h : WalH GF) (W' : WalFs.WalGS GF) (md : WalMeta) (m : Nat) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop(WalFs.walCrashWal h.W W' ∗ walLentAt h md m ∗ WalFs.walUnlockedTok (W := W') ∗
    Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half)

/-- **Raft's crashed state as `raftProtoX`** (E1) from `rnDurK_crashW.law`'s post at the kept prefix `Hc` read as `σ`:
at `Hc = []` (no `Save` kept: the read-back is `walFresh`) raft's initial state (`raftState_init_of_fresh`); else I-R
at `σ` (`raftDurAt`: `crashImageR` from the post's certificates). -/
theorem raftProtoX_of_crashW (cl : Cluster) (id : w64) (S : RaftState) (σ : StorContents) (l : List LogEntry)
    (Hc : WalHist) (md : WalMeta)
    (hf : StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ ∧ walRead Hc = some σ) :
    ⊢ raftState (GF := GF) cl id S -∗ nodeVacant cl id -∗ walSnapCert cl σ -∗ isCommittedLogLb cl l -∗
      raftProtoX cl id (walAbsOfHist md Hc Hc.length) := by
  obtain ⟨hh, hb, hda, hrf, hrd⟩ := hf
  iintro HS Hv #Hsc #Hl
  by_cases hne : walNz Hc = []
  · have hrd' : walRead ([] : WalHist) = some σ := by rw [← hne, walRead_walNz]; exact hrd
    rw [walRead_nil'] at hrd'
    cases hrd'
    have hc : (walAbsOfHist md Hc Hc.length).contents? = none := by
      rw [walAbsOfHist_nz_nil md _ hne]; rfl
    simp only [raftProtoX, hc]
    ihave HS' := raftState_init_of_fresh cl id S hh $$ HS
    icases HS' with ⟨HS, %hS⟩
    subst hS
    iframe HS Hv
  · iapply (raftProtoX_of_durAt (walAbsOfHist_contents md _ hne hrd))
    iunfold raftDurAt
    iframe HS Hv
    iunfold wal.crashImageR
    isplitr
    · ipureintro; exact ⟨hh, hrf⟩
    isplitr
    · iexact Hsc
    iexists l
    iframe Hl
    ipureintro; exact ⟨hb, hda⟩

/-- **The dist's certificate of record `0`** (C9; `SDK`'s `0` arm does not carry it): the backend's durable floor is at
least `0` (`monoNatLbOwn_0`). -/
theorem srvSnapSd_zero (γd γf : GName) : ⊢ |==> □ bkImage.srvSnapSd (GF := GF) γd γf (W64 0) := by
  imod (monoNatLbOwn_0 (GF := GF) γf) with #H
  imodintro
  imodintro
  iunfold bkImage.srvSnapSd
  iright
  have h0 : uint.nat (W64 0) = 0 := rfl
  rw [h0]
  iexact H

/-- **The slot's reads' facts at a restart, at the dist's certificates** (C9: `rnDurK_allocH.law`'s premise at
`sd := srvSnapSd γd γf`, from the image's WAL slice, its committed bound and the records' certificates the data store's
open gives). -/
theorem walReadsCommitted_of_WOk_srv (cl : Cluster) (γd γf : GName) (md : WalMeta) (Hs : WalHist) (n : Nat)
    (C : List LogEntry) (A : List Nat)
    (hW : Skel.Model.WOk (P := etcd_dist.Skel.skelP) C (etcd_dist.Skel.walOf (walAbsOfHist md Hs n)) A) :
    ⊢ isCommittedLogLb (GF := GF) cl C -∗ (□ ∀ j, ⌜j ∈ A⌝ → SDK (bkImage.srvSnapSd γd γf) j) ==∗
      walReadsCommitted cl (bkImage.srvSnapSd γd γf) 0 Hs := by
  iintro #HC #HA
  imod (srvSnapSd_zero γd γf) with #H0
  imodintro
  iapply (walReadsCommitted_of_WOk cl (bkImage.srvSnapSd γd γf) md Hs n C A hW) $$ HC HA H0

end born

end Robust
end EtcdGrove
end Perennial
