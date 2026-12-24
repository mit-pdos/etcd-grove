import Code.go_etcd_io.etcd.server.v3.etcdserver
import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber
import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.monitorProbingStatus
import Proof.github_com.xiang90.probing.AddHTTP
import Proof.github_com.xiang90.probing.Status
import Proof.github_com.xiang90.probing.Record
import Proof.github_com.xiang90.probing.Worker
import Proof.github_com.xiang90.probing.ProbeHTTP
import Proof.github_com.xiang90.probing.ProbeDecoder
import Proof.net.http.Proved
import Proof.net.http.AxiomsCore
import Proof.fmt.Link
import Proof.go_uber_org.zap.Duration
import Proof.go_uber_org.zap.String
import Proof.go_uber_org.zap.Error
import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
import Perennial.Proof.time.Link

namespace Perennial.EtcdGrove
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem rafthttp.addPeerToProber.conditional
    (fresh : GoInterface → IProp GF)
    (hGet : probing.literalGET (GF := GF))
    (hTrip : probing.namesGET fresh)
    (hDecode : probing.decodeProbe.spec (hG := hG) (probing.probeDecoder fresh)) :
    rafthttp.addPeerToProber.spec (GF := GF) (hG := hG) :=
  rafthttp.addPeerToProber.wp_proof
    (probing.prober.AddHTTP.wp_proof time.wp_NewTicker
      (probing.prober.worker.wp_proof
        (probing.getProbe.wp_of_literal hGet http.readerHas_nil)
        (probing.tripProbe.wp_of_names fresh hTrip)
        (probing.NewDecoder.wp_proof fresh) hDecode http.RespCloseAny_ok
        fmt.wp_ErrorfPlain time.Ticker.wp_Stop time.wp_Now time.wp_Since
        (probing.status.record.wp_proof time.wp_Now time.Time.wp_Sub)
        probing.status.recordFailure.wp_proof))
    probing.prober.Status.wp_proof
    (rafthttp.monitorProbingStatus.wp_proof time.wp_After time.Duration.wp_Seconds
      probing.status.StopNotify.wp_proof probing.status.Health.wp_proof
      probing.status.Err.wp_proof probing.status.SRTT.wp_proof probing.status.ClockDiff.wp_proof
      zap.String.wp_proof zap.Duration.wp_proof zap.Error.wp_proof backend.zap.Logger.wp_Warn)
    zap.String.wp_proof zap.Error.wp_proof backend.zap.Logger.wp_Warn

#print axioms rafthttp.addPeerToProber.conditional
end Perennial.EtcdGrove
