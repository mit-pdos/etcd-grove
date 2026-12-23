/- Allocate the concrete server and freeze the client pointer it shares. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.NewElectionServer

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.v3election

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.etcd.server.v3.etcdserver.api.v3election

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3election.Assumptions]

theorem NewElectionServer.wp_proof : NewElectionServer.spec (GF := GF) := by
  intro cl
  wp_start
  iapply wp_fupd
  wp_auto
  wp_alloc es as Hes
  wp_auto
  ihave %hn := typedPointsto_not_null _ _ _ $$ Hes
  iStructNamed Hes
  ipersist c
  imodintro
  iapply HΦ
  unfold isElectionService isElectionServer
  iexists es
  iframe c
  ipureintro; exact ⟨rfl, hn⟩

end Perennial.EtcdGrove.v3election
