/- Lean-first (no Rocq counterpart).

**An auth-off member's certified logs are within its workload** (#81, the Watch reply bound's step W4, 2026-12-06;
plan `grpc/s14w/WATCH-PLAN.md` §2.2): `v3rpc.histLbInW` of the member's watch facts (`etcdstart.srvWOf E γr false`,
as `ServeOffWatch.lean` binds them), the hypothesis of the Watch handler's reply bound (`v3rpc.mvccOk_replyLe`).
Proof-internal: no trust, no spec.

* `kvInv_inRevsA` (`kvInv_inA`'s counterpart, `ReplyBound.lean`): the KV model of a committed raft prefix is within
  the pinned workload and of at most `max 1 w.writesMax` changes per revision (the KV invariant's `kvWork` at the pin,
  `kvModel_in`, `kvModel_revsLe_boot`), the KV names' start log the boot log `[[], []]` (`NewServer.spec`'s premise,
  `ρ.rd.kv.log0 = [[], []]`: the composition discharges it).
* `histLbInW_srvWOf`: a certified log (`srvApi.histLb`) is a prefix of a committed prefix's model (`kvNx`), so it is
  within the workload too.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchReplyBound
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVWorkloadRevs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Served

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A committed raft prefix's model is within the pinned workload, and of at most `max 1 w.writesMax` changes
per revision** (`kvInv_inA`'s counterpart, at the boot log `[[], []]`). -/
theorem kvInv_inRevsA (γr : ReadNames) (A : List EntryModel) (w : KVWl) (h0 : γr.kv.log0 = [[], []]) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ kvWlIs γr.kv (some w) -∗
      srvRLogLb γr.raft A ={⊤}=∗ ⌜mvcc.LogIn w.keys w.valMax (kvModel γr.kv A) ∧
        mvcc.LogRevsLe (max 1 w.writesMax) (kvModel γr.kv A)⌝ := by
  iintro #HkI #HrI #Hpin #HA
  iunfold kvInv at HkI
  icases HkI with ⟨#HkI, #HkISh, -⟩
  have HkvM := kvMainN_sub
  iinv HkI with >Hi Hclose
  icases Hi with ⟨%Lf, HLf, Hσ', Hh, %Hok', #Hw, HG⟩
  ihave #Hw2 := Hw
  iunfold kvWork at Hw2
  icases Hw2 with ⟨-, -, %wl, #Hpin0, %Hwl⟩
  ihave %Hag := kvWlIs_agree γr.kv wl (some w) $$ Hpin0 Hpin
  imod srvRLog_lb γr.raft (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    Lf A $$ HrI HLf HA with ⟨HLf, %Hp⟩
  ihave %HAi := srvRLogLb_idx γr.raft A $$ HA
  imod Hclose $$ [HLf Hσ' Hh HG] with -
  · inext; iexists Lf; iframe HLf Hσ' Hh Hw HG; ipureintro; exact Hok'
  imodintro
  ipureintro
  subst Hag
  obtain ⟨A', hA'L, hA'⟩ := srv_eqv_prefix γr.raft A Lf HAi Hp.1 Hp.2.1 Hp.2.2
  rw [(kvModel_eqv γr.raft γr.kv A A' hA' Hok'.2.2.2.1).1]
  have hw := kvWlOk_prefix hA'L Hwl.1
  exact ⟨kvModel_in γr.kv A' w hw, kvModel_revsLe_boot γr.kv A' w hw h0⟩

variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **An auth-off member's certified logs are within its pinned workload** (`v3rpc.histLbInW` of its watch facts;
see the file header). -/
theorem histLbInW_srvWOf (E : apply.AEnv GF) (γr : ReadNames) (w : KVWl) (h0 : γr.kv.log0 = [[], []]) :
    ⊢ srvKVInvs E γr -∗ kvWlIs γr.kv (some w) -∗ v3rpc.histLbInW (etcdstart.srvWOf E γr false) w := by
  simp only [v3rpc.histLbInW, etcdstart.srvWOf]
  iintro #Hinvs #Hpin
  iintro !> %L HL
  iunfold srvApi.histLb at HL
  icases HL with ⟨-, %L', %HL', #Hx, -, -⟩
  iunfold srvApi.kvNx at Hx
  icases Hx with ⟨%A, #HA, %hA⟩
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, -, #HrI, -⟩
  imod kvInv_inRevsA γr A w h0 $$ HkI HrI Hpin HA with %h
  imodintro
  ipureintro
  rw [hA.1] at h
  exact ⟨h.1.prefix HL'.1, h.2.prefix HL'.1⟩

end lemmas

end EtcdGrove
end Perennial
