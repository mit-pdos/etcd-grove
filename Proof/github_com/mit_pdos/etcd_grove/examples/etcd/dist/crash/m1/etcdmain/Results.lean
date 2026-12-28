/-
**etcd's real `main` at a deployment's member, as a root of the trust report** (p2-etcdmain-tcb, 2026-12-28; coordinator-E's follow-up on #102,
8145108784). `Stage1.etcdMain_linked` (`crash/m1/EtcdMainLinked.lean`) is used by no top-level theorem yet, so no root of `etc/tcb-report.py` reached
it and the axioms it rests on (`grpcCliPI_first`, `http.ServerServe_noConn_implOk`, ...) were tracked by no collection. `etcdMain_linked_result`
restates it, as it is (its hypothesis `etcdmain.MainLaws` included); `etc/tcb-collections/etcd-main.txt` keeps its baseline. Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainLinked

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist

/-- `Skel.Stage1.etcdMain_linked`, restated. -/
theorem etcdMain_linked_result : type_of% @Skel.Stage1.etcdMain_linked := @Skel.Stage1.etcdMain_linked

#print axioms etcdMain_linked_result

end Perennial.EtcdGrove.etcd_dist
