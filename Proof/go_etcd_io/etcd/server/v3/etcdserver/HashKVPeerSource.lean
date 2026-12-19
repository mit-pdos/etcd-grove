/- The peer handler gets its answer from one atomic HashByRev sample.
The store can supply the same read update to concurrent requests. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs
public import Proof.go_etcd_io.etcd.server.v3.lease.MvccShapes
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The payload of the read is retained until the handler learns the
returned hash and header. It refers to the sampled state even when a
compaction or a write has since completed. -/
def hkvSample (Hk : HkvAns GF) (rev : w64) (σ : MvccState) : IProp GF :=
  iprop(□ ∀ (kh : KeyValueHash) (cur : w64),
    ⌜mvcc.hashAnswerAt σ.log σ.crev rev kh cur⌝ -∗
      Hk rev ⟨cur, kh.Hash', kh.CompactRevision', kh.Revision'⟩)

def hkvAnsSrc (g : MvccName) (Hk : HkvAns GF) : IProp GF :=
  iprop(□ ∀ rev : w64, srvApi.auRead g (hkvSample Hk rev))

instance hkvAnsSrc_persistent (g : MvccName) (Hk : HkvAns GF) :
    Persistent (hkvAnsSrc g Hk) := by
  unfold hkvAnsSrc
  infer_instance

omit [GooseSemantics] [GooseInterp] go_gctx hG sem in
/-- The successful call's answer is available to the HTTP handler after
serialization. A failed call cannot be used to justify a 200 response. -/
theorem hkvBodyOk_of_sample (Hk : HkvAns GF) (R : http.HReq) (kh : KeyValueHash) (cur : w64) :
    hashSamplePost (hkvSample Hk (hkvReqRev R)) (hkvReqRev R) kh cur GoInterface.nil ⊢
      hkvBodyOk Hk R (hkvJson ⟨cur, kh.Hash', kh.CompactRevision', kh.Revision'⟩) := by
  iintro H
  iunfold hashSamplePost at H
  icases H with ⟨%σ, Hread, %hs⟩
  iunfold hkvSample at Hread
  icases Hread with #Hread
  iunfold hkvBodyOk
  iexists ⟨cur, kh.Hash', kh.CompactRevision', kh.Revision'⟩
  isplitr
  · ipureintro; rfl
  imodintro
  iapply Hread $$ %kh %cur %(hs.2 rfl)

end Perennial.EtcdGrove
end
