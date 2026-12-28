import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__AddPeer
import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport__Start
import Proof.github_com.xiang90.probing.DirectDecode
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
import Proof.encoding.json.Codec.Decoder__fetch_conn
import Proof.encoding.json.Codec.Decoder__badStart_reader
import Proof.encoding.json.ScanFirst
import Proof.encoding.json.Codec.Decoder__readValue_reader
import Proof.encoding.json.Codec.endsInNumber
import Proof.encoding.json.Codec.isSpace
import Proof.encoding.json.Codec.skipSpace
import Proof.fmt.Link
import Proof.go_uber_org.zap.Duration
import Proof.go_uber_org.zap.String
import Proof.go_uber_org.zap.Error
import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link
import Perennial.Proof.time.Link

noncomputable section
namespace Perennial.EtcdGrove.probing
open Iris Iris.BI Iris.ProofMode
open scoped Perennial.EtcdGrove.http

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Return only the original context, the request and its empty stream. -/
def literalImpl (make : val) (Q : http.HttpPreds GF) : Prop :=
  ∀ (host u : GoString), http.urlHostOk host →
    u = go!"http://" ++ host ++ go!"/raft/probing" →
    ⊢ {{ http.bodyHas (GF := GF) GoInterface.nil (.fixed []) }}
      (App (App (App (Val make) (Val #(go!"GET"))) (Val #u)) (Val #GoInterface.nil))
    {{ (r : Loc), RET (PairV #r #GoInterface.nil);
        http.reqOwnP Q r (http.getReq host go!"/raft/probing") ∗ http.reqStreamP Q r (.fixed []) ∗
        http.reqCtxP Q r _root_.Perennial.context.backgroundCtxVal }}

structure Bodies [GooseExts] where
  empty : val
  plain : val
  signal : val
  gzip : val

def Bodies.forType (b : Bodies) (t : go.GoType) (f : val) : Prop :=
  (t = net.http.noBody.ty ∧ f = b.empty) ∨
  (t = go.GoType.PointerType net.http.body.ty ∧ f = b.plain) ∨
  (t = go.GoType.PointerType net.http.bodyEOFSignal.ty ∧ f = b.signal) ∨
  (t = go.GoType.PointerType net.http.gzipReader.ty ∧ f = b.gzip)

/-- A zero-byte EOF or unexpected EOF can trigger a second fetch after a
number. In that case later reads cannot yield bytes. No guarantee of
progress. A read may return data and an error together and use the
remainder of the destination as scratch. TestProbeTerminalReads in
probe_test.go checks three further nonempty reads before Close after
zero-byte EOF and unexpected EOF, including truncated gzip responses.
Go 1.27.3, HTTP/1.1 and HTTP/2, 20 runs with -race. The peer URL in
this proof uses plain HTTP/1.1. -/
def canRead (read : val) (v : val) (S : Bool → IProp GF) : IProp GF :=
  iprop(□ ∀ (dead : Bool) (p : GoSlice) (xs : List w8) (eof ue : GoInterface),
    {{ S dead ∗ p ↦* xs ∗ globalAddr _root_.Perennial.io.EOF ↦□ eof ∗
        globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ue }}
      (App (App (Val read) (Val v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys c : List w8, ⌜sint.Z n = ys.length ∧ _root_.Perennial.io.scratchOut xs ys c ∧
        (dead = true → ys = []) ∧ _root_.Perennial.io.ptrTyped err⌝ ∗
        p ↦* c ∗ http.errStrOk err ∗
        S (dead || (decide (ys = []) && (decide (err = eof) || decide (err = ue)))) }})

instance (read v : val) (S : Bool → IProp GF) : Persistent (canRead read v S) := by
  unfold canRead; infer_instance

def atRead (reads : Bodies) (rd : GoInterface) (dead : Bool) : IProp GF :=
  iprop(∃ (ri : GoInterfaceOk) (read : val) (S : Bool → IProp GF),
    ⌜rd = .ok ri ∧ reads.forType ri.ty read⌝ ∗ canRead read ri.v S ∗ S dead)

abbrev fresh (reads : Bodies) (rd : GoInterface) : IProp GF := atRead reads rd false

/-- Close is a single-use triple. In particular no read or reusable
close permission is requested for an upgraded connection. -/
def rights (Q : http.HttpPreds GF) (reads closes : Bodies) (upgrade : val)
    (st : w64) (rd : GoInterfaceOk) : IProp GF :=
  if st = W64 200 then iprop(http.respCloserP Q (.ok rd) ∗ fresh reads (.ok rd))
  else iprop(∃ (close : val) (P : IProp GF), ⌜closes.forType rd.ty close ∨
      (st = W64 101 ∧ rd.ty = go.GoType.PointerType net.http.readWriteCloserBody.ty ∧
        close = upgrade)⌝ ∗
    P ∗ {{ P }} (App (App (Val close) (Val rd.v)) (Val #()))
    {{ (e : GoInterface), RET #e; True }})

def tripImpl (trip : val) (Q : http.HttpPreds GF) (reads closes : Bodies) (upgrade : val) : Prop :=
  ∀ (tr r : Loc) (host : GoString) (P : http.Proto GF), http.urlHostOk host →
    http.namesOnlyReq (http.getReq host go!"/raft/probing") →
    ⊢ {{ http.httpProtoAtP Q host P ∗ http.transportOkP Q tr ∗ http.reqOwnP Q r (http.getReq host go!"/raft/probing") ∗
        http.reqStreamP Q r (.fixed []) ∗ http.reqCtxP Q r _root_.Perennial.context.backgroundCtxVal }}
      (App (App (Val trip) (Val #tr)) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
       (⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err) ∨
       ⌜err = GoInterface.nil⌝ ∗ ∃ (st : w64) (msg : GoString) (rd : GoInterfaceOk),
         http.respF go!"StatusCode" resp ↦□ st ∗ http.respF go!"Status" resp ↦□ msg ∗
         http.respF go!"Body" resp ↦□ GoInterface.ok rd ∗ rights Q reads closes upgrade st rd }}

def readBodies : Bodies :=
  ⟨net.http.noBody.Read.impl, net.http.body.Read.impl,
    net.http.bodyEOFSignal.Read.impl, net.http.gzipReader.Read.impl⟩

def closeBodies : Bodies :=
  ⟨net.http.noBody.Close.impl, net.http.body.Close.impl,
    net.http.bodyEOFSignal.Close.impl, net.http.gzipReader.Close.impl⟩

variable [net.http.Assumptions]

theorem getOfImpl (h : literalImpl net.http.NewRequest.impl (httpPredsLit : http.HttpPreds GF)) :
    literalGET (GF := GF) := by
  unfold literalGET
  simp only [func_unfold]
  exact h

theorem closeOfImpl (up : val)
    [MethodUnfold (go.GoType.PointerType net.http.readWriteCloserBody.ty) go!"Close" up]
    (st : w64) (rd : GoInterfaceOk) :
    rights (httpPredsLit : http.HttpPreds GF) readBodies closeBodies up st rd ⊢
      probeBody (fresh readBodies) st rd := by
  unfold rights probeBody
  split
  · exact .rfl
  iintro ⟨%f, %P, %hf, HP, #Hclose⟩
  have hm : MethodUnfold rd.ty go!"Close" f := by
    rcases hf with (⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩) | ⟨_, ht, rfl⟩ <;>
      rw [ht] <;> (try simp only [closeBodies]) <;> infer_instance
  iexists P
  iframe HP
  iintro %Φ !> HP HΦ
  wp_method_call
  wp_apply Hclose $$ [$HP] as %e Hpost
  iapply HΦ; iexact Hpost

theorem tripOfImpl (up : val)
    [MethodUnfold (go.GoType.PointerType net.http.readWriteCloserBody.ty) go!"Close" up]
    (h : tripImpl net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds GF)
      readBodies closeBodies up) :
    namesGET (GF := GF) (fresh readBodies) := by
  intro t r host P hh hn
  have ht := h t r host P hh hn
  simp only [http.httpProtoAtP_lit, http.transportOkP_lit, http.reqOwnP_lit, http.reqStreamP_lit, http.reqCtxP_lit] at ht
  wp_start as H
  wp_apply ht $$ [$H] as %resp %err Hres
  iapply HΦ
  icases Hres with (Herr | ⟨%he, %code, %msg, %rd, Hcode, Hmsg, Hrd, Hr⟩)
  · ileft; iexact Herr
  iright
  isplitr
  · ipureintro; exact he
  iexists code, msg, rd
  iframe Hcode Hmsg Hrd
  iapply closeOfImpl up $$ Hr

/-- The decoder gets the actual Read method, and a new state for each
successive fetch. Even at a registered HTTP address the decoder does
not rely on an authenticated response prefix. -/
theorem readOfImpl (rd : GoInterfaceOk) (dead : Bool) (p : GoSlice)
    (xs : List w8) (eof ue : GoInterface) :
    ⊢ {{ atRead (GF := GF) readBodies (.ok rd) dead ∗ p ↦* xs ∗
          globalAddr _root_.Perennial.io.EOF ↦□ eof ∗
          globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ue }}
      (App (Val #(methods rd.ty go!"Read" rd.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys c : List w8, ⌜sint.Z n = ys.length ∧ _root_.Perennial.io.scratchOut xs ys c ∧
        (dead = true → ys = []) ∧ _root_.Perennial.io.ptrTyped err⌝ ∗
        p ↦* c ∗ http.errStrOk err ∗
        atRead readBodies (.ok rd)
          (dead || (decide (ys = []) && (decide (err = eof) || decide (err = ue)))) }} := by
  iintro %Φ !> ⟨Hr, Hp, #Heof, #Hue⟩ HΦ
  iunfold atRead at Hr
  icases Hr with ⟨%ri, %f, %S, %hpair, #Hread, HS⟩
  obtain ⟨he, hf⟩ := hpair
  injection he with he
  subst ri
  have hm : MethodUnfold rd.ty go!"Read" f := by
    rcases hf with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ <;>
      rw [ht] <;> simp only [readBodies] <;> infer_instance
  wp_method_call
  iunfold canRead at Hread
  ihave Ha := Hread $$ %dead %p %xs %eof %ue
  wp_apply Ha $$ [$HS $Hp $Heof $Hue] as %n %err ⟨%ys, %c, %Hout, Hp, Herr, HS⟩
  iapply HΦ
  iexists ys, c
  iframe Hp Herr
  isplitr
  · ipureintro; exact Hout
  iunfold atRead
  iexists rd, f, S
  iframe HS
  isplitl
  · ipureintro; exact ⟨rfl, hf⟩
  iunfold canRead; iexact Hread

#print axioms getOfImpl
#print axioms tripOfImpl
#print axioms readOfImpl
end Perennial.EtcdGrove.probing

namespace Perennial
open _root_.Perennial.go

/-- The pointer receiver loads the embedded interface before dispatch.
The generated ptr_Close_unfold checks this exact term. -/
def EtcdGrove.probing.upgradeClose [GooseExts] [GoGlobalContext] : val :=
  LamV "$r" (App (Val (GoInstruction (MethodResolve io.ReadWriteCloser.ty go!"Close")))
    (App (Val (GoInstruction (GoLoad io.ReadWriteCloser.ty)))
      (App (Val (GoInstruction (StructFieldRef net.http.readWriteCloserBody.ty go!"ReadWriteCloser")))
        (Var "$r"))))

end Perennial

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
    rafthttp.addPeerToProber.directSpec (GF := GF) (hG := hG) :=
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

open scoped Perennial.EtcdGrove.http

/-- Both HTTP premises now refer only to the specific bodies and the
sealed HTTP predicates. Decoding the payload is still a separate proof. -/
theorem rafthttp.addPeerToProber.ofHTTP
    (hMake : probing.literalImpl net.http.NewRequest.impl (httpPredsLit : http.HttpPreds GF))
    (hTrip : probing.tripImpl net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds GF)
      probing.readBodies probing.closeBodies probing.upgradeClose)
    (hDecode : probing.decodeProbe.spec (hG := hG)
      (probing.probeDecoder (probing.fresh probing.readBodies))) :
    rafthttp.addPeerToProber.directSpec (GF := GF) (hG := hG) := by
  letI : MethodUnfold (go.GoType.PointerType net.http.readWriteCloserBody.ty) go!"Close"
      probing.upgradeClose := net.http.readWriteCloserBody.TypeAssumptions.ptr_Close_unfold
  exact rafthttp.addPeerToProber.conditional _ (probing.getOfImpl hMake)
    (probing.tripOfImpl probing.upgradeClose hTrip) hDecode

#print axioms rafthttp.addPeerToProber.ofHTTP
end Perennial.EtcdGrove

namespace Perennial.EtcdGrove.probing
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [github_com.xiang90.probing.Assumptions]

/-- The 200 response read permission suffices for the translated fetch
loop, including any zero-length reads before it returns. -/
theorem fetchOfRead (rd : GoInterfaceOk) :
    encoding.json.Decoder.fetch_reader.spec rd
      (atRead readBodies (.ok rd)) (http.errStrOk (GF := GF)) :=
  encoding.json.Decoder.fetch_reader.wp_proof rd _ _ (readOfImpl rd)

#print axioms fetchOfRead
#print axioms encoding.json.Decoder.fetch_conn.wp_proof

open Iris.ProofMode _root_.Perennial.encoding.json

/-- An invalid prefix may consume more of the HTTP body. Even a
transport failure during that search results in a printable JSON error. -/
theorem badStartOfRead (rd : GoInterfaceOk)
    (dec : Loc) (d : Decoder) (bs : List w8) (dead : Bool) (xe : Loc) (ue : GoInterface)
    (hr : d.r' = .ok rd) (hne : ue ≠ .nil) (hoff : Decoder.firstOffsets d) :
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
       globalAddr io.ErrUnexpectedEOF ↦□ ue ∗
       globalAddr io.EOF ↦□ interface.mkOk (go.GoType.PointerType errors.errorString.ty) #xe ∗
       dec ↦ d ∗ d.buf' ↦* bs ∗ ownSliceCap w8 d.buf' (DFrac.own 1) ∗
       atRead readBodies (.ok rd) dead }}
      (App (Val (dec @!! go.GoType.PointerType Decoder.ty @!! go!"badStart")) (Val #(W64 0)))
    {{ (err : GoInterface), RET #err; ∃ d' : Decoder, dec ↦ d' ∗ http.errStrOk err ∗
       ⌜err ≠ .nil ∧ d'.r' = d.r' ∧ d'.err' = d.err'⌝ }} := by
  iintro %Φ !> H HΦ
  iapply wp_fupd
  wp_apply (Decoder.firstBadStart rd _ _ (fetchOfRead rd)
    (skipSpace.wp_proof isSpace.wp_proof) dec d bs dead xe ue hr hne hoff)
    $$ [H] as %x ⟨%d', %e, Hd, Hx, %He⟩
  · iexact H
  imod SyntaxError.Error.wp_proof x e $$ Hx with Hmsg
  imodintro
  iapply HΦ
  iexists d'
  iframe
  ipureintro
  exact ⟨(by intro h; cases h), He⟩

#print axioms badStartOfRead
#print axioms encoding.json.firstValue_slice

/-- For one probe the Scan field is enough to run readValue. On success
Health can consume the valid bytes. On error the caller can log it. -/
theorem readValueOfRead (rd : GoInterfaceOk) (dec c : Loc) (fs : GoFunc) :
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗
       structFieldRef Codec go!"Scan" c ↦□ fs ∗ models_lab.jsoncodec.scanOk JsonScan.scanF fs ∗
       dec ↦ Decoder.mk (.ok rd) slice.nil 0 0 0 .nil false ∗ fresh readBodies (.ok rd) }}
      (App (Val (dec @!! go.GoType.PointerType Decoder.ty @!! go!"readValue")) (Val #c))
    {{ (b : GoSlice) (err : GoInterface), RET (PairV #b #err);
      ∃ d : Decoder, dec ↦ d ∗ ⌜d.r' = .ok rd ∧ d.err' = .nil⌝ ∗
        ((⌜err = .nil⌝ ∗ ∃ bs : List w8, b ↦* bs ∗ ⌜models_lab.jsoncodec.jsonValid JsonScan.scanF bs⌝) ∨
         (⌜err ≠ .nil⌝ ∗ http.errStrOk err)) }} := by
  iintro %Φ !> ⟨#Hp, #Hfs, #Hscan, Hd, Hr⟩ HΦ
  icases ioErrors $$ Hp with ⟨%xe, %xu, #He, #Hu, #Hpe, #Hpu⟩
  have hskip := skipSpace.wp_proof (hG := hG) isSpace.wp_proof
  have hfetch := fetchOfRead (hG := hG) rd
  have hbad := Decoder.firstBadStart rd _ _ hfetch hskip
  have hrv := Decoder.firstReadValue rd _ _ hfetch hskip endsInNumber.wp_proof hbad
  iapply wp_fupd
  wp_apply hrv dec c fs xe xu $$ [Hd Hr] as %b %err ⟨%d, Hd, %Hd0, H⟩
  · iframe Hd Hr Hfs Hscan He Hu
  icases H with (Hok | ⟨%Hne, Herr⟩)
  · imodintro
    iapply HΦ
    iexists d
    iframe Hd
    isplitr
    · ipureintro; exact Hd0
    ileft; iexact Hok
  ihave Hprint : (|==> http.errStrOk (GF := GF) err) $$ [Herr]
  · icases Herr with (%Hio | HE | ⟨%x, %e, Hx, %Heq⟩)
    · imodintro
      rcases Hio with rfl | rfl
      · iexact Hpe
      · iexact Hpu
    · imodintro; iexact HE
    · subst err; iapply SyntaxError.Error.wp_proof x e $$ Hx
  imod Hprint
  imodintro
  iapply HΦ
  iexists d
  iframe Hd
  isplitr
  · ipureintro; exact Hd0
  iright; iframe
  ipureintro; exact Hne

#print axioms readValueOfRead
end Perennial.EtcdGrove.probing

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode
open scoped Perennial.EtcdGrove.http
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [HasExt reflectExt]

/-- A successful GET starts with a fresh reader. The first Decode can consume
that permission. Its separate Close right stays with the worker. -/
theorem probing.decodeProbe.direct [github_com.xiang90.probing.Assumptions]
    (htime : probing.timeSpec (hG := hG)) :
    probing.decodeProbe.spec (hG := hG)
      (probing.probeDecoder (probing.fresh probing.readBodies)) := by
  intro d hh
  iintro %Φ ⟨#Hpkg, #Hdir, Hd, Hh⟩ HΦ
  iunfold probing.probeDecoder at Hd
  icases Hd with ⟨%rd, Hd, Hr⟩
  ihave #Hjson : isPkgInit (PROP := IProp GF) pkg_id.encoding.json $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Ht : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  iapply probing.decodeHealth rd (probing.atRead probing.readBodies (.ok rd))
    (probing.readOfImpl rd) htime d hh $$ [Hd Hr Hh]
  · iframe Hjson Hdir Hd Hr Hstr Ht Hh
  iexact HΦ

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- The caller passes the read-only registry observation from boot. The
two HTTP contracts and the time parser are the remaining external calls. -/
theorem rafthttp.addPeerToProber.direct
    (hMake : probing.literalImpl net.http.NewRequest.impl (httpPredsLit : http.HttpPreds GF))
    (hTrip : probing.tripImpl net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds GF)
      probing.readBodies probing.closeBodies probing.upgradeClose)
    (htime : probing.timeSpec (hG := hG)) :
    rafthttp.addPeerToProber.directSpec (GF := GF) (hG := hG) :=
  rafthttp.addPeerToProber.ofHTTP hMake hTrip (probing.decodeProbe.direct htime)

/-- The ordinary AddPeer interface still suffices for snapshot recovery.
The live transport carries the registry observation for both probers. -/
theorem rafthttp.Transport.AddPeer.direct
    (hNewURLs : types.NewURLs.spec (GF := GF) (hG := hG))
    (hFollower : v2stats.LeaderStats.Follower.spec (GF := GF) (hG := hG))
    (hStartPeer : rafthttp.startPeer.spec (GF := GF) (hG := hG))
    (hMake : probing.literalImpl net.http.NewRequest.impl (httpPredsLit : http.HttpPreds GF))
    (hTrip : probing.tripImpl net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds GF)
      probing.readBodies probing.closeBodies probing.upgradeClose)
    (htime : probing.timeSpec (hG := hG))
    (hIDString : types.ID.String.spec (GF := GF) (hG := hG))
    (hIDStringPtr : types.ID.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hZString : zap.String.spec (GF := GF) (hG := hG))
    (hZStrings : zap.Strings.spec (GF := GF) (hG := hG)) :
    rafthttp.Transport.AddPeer.spec (GF := GF) (hG := hG) :=
  rafthttp.Transport.AddPeer.wp_proof hNewURLs hFollower hStartPeer
    (rafthttp.addPeerToProber.direct hMake hTrip htime) hIDString hIDStringPtr hInfo hZString hZStrings

#print axioms rafthttp.Transport.Start.wp_proof
#print axioms rafthttp.Transport.AddPeer.direct
#print axioms probing.decodeProbe.direct
#print axioms rafthttp.addPeerToProber.direct
end Perennial.EtcdGrove
