/-
**The peer listener of an `embed.Etcd` and what serves it** (`server/embed/etcd.go`; Lean-first, no Rocq counterpart).

* `peerAp pa Pp` (the `Ap` of `StartParts.lean`): the peer URLs are one URL, at the address `pa`, whose HTTP protocol is `Pp`.
* `peerLis pa Pp` (its `Lp`): the listener that `configurePeerListeners` opens there, to be served once by the protocol.
* `NewPeerHandler.law`: `etcdhttp.NewPeerHandler` of the started server, from `U`: a handler of `pa`, the resources of its requests, and what remains (`V`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts
public import Proof.net.http.Preds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
def embed.peerAp (pa : GoString) (Pp : http.Proto GF) (lus : List _root_.Perennial.net.url.URL) : IProp GF :=
  iprop((∃ u : _root_.Perennial.net.url.URL, ⌜lus = [u] ∧ u.Host' = pa⌝) ∗ http.httpProtoAtG (Gg := hG.goose_globalGS) pa Pp)

instance embed.peerAp_persistent (pa : GoString) (Pp : http.Proto GF) (lus : List _root_.Perennial.net.url.URL) :
    Persistent (embed.peerAp (hG := hG) pa Pp lus) := by
  unfold embed.peerAp; infer_instance

theorem embed.peerAp_one (pa : GoString) (Pp : http.Proto GF) (lus : List _root_.Perennial.net.url.URL) :
    embed.peerAp (hG := hG) pa Pp lus ⊢ ⌜lus.length = 1⌝ := by
  unfold embed.peerAp
  iintro ⟨⟨%u, %h⟩, -⟩
  ipureintro; rw [h.1]; rfl

/-- See the file header. The names of the network's ghost state are the address's, not known here (`http.httpProtoAtG`). -/
def embed.peerLis (pa : GoString) (Pp : http.Proto GF) (l : GoInterface) : IProp GF :=
  iprop(⌜Pp.srvOk ∧ Pp.namesOnlyOk⌝ ∗ ∃ (_ : HasExt netExt) (π : NetProtoGS),
    addrProto (Gg := hG.goose_globalGS) (π := π) pa (http.httpCliP Pp) (http.httpSrvP Pp) ∗
    lisServe l (netAccepted pa (fun _ => http.httpCliP Pp) (fun _ => http.httpSrvP Pp)))

variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- The copies of `Rs` that `http.Server.Serve` lends its handler's calls, one each (`http.httpProcSlots`, net/http's bound). -/
abbrev embed.peerSlots (Rs : IProp GF) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate http.httpProcSlots (), Rs)

/-- See the file header. -/
abbrev embed.NewPeerHandler.law (H : http.HttpNet GF) (pa : GoString) (U V : Loc → IProp GF) : Prop :=
  ∀ (lg srv : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ U srv }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewPeerHandler)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #srv : GoInterface)))
  {{ (h : GoInterface), RET #h; ∃ Rs : IProp GF, http.handlerOk H pa iprop(Rs ∗ threadTok) h ∗
      embed.peerSlots Rs ∗ V srv }}

/-- A `peerListener`'s new `serve` function, `servePeers`'s: to be called once, by a thread with a token of level `1`. -/
def embed.serveFnOk (f : GoFunc) : IProp GF :=
  iprop(levelTok 1 -∗ WP (App (Val #f) (Val #())) {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗ levelTok 1 }})

/-- A listener's `Addr`, and the address's `String`. -/
theorem embed.lisClosable_addr (l : GoInterface) :
    lisClosable l ⊢ ∃ ii jj : GoInterfaceOk, ⌜l = GoInterface.ok ii⌝ ∗
      (□ {{ (True : IProp GF) }} (App (Val #(methods ii.ty go!"Addr" ii.v)) (Val #())) {{ RET #(GoInterface.ok jj); True }}) ∗
      fmt.stringMethodSpec (GF := GF) jj go!"String" := by
  iintro #Hl
  iunfold lisClosable at Hl
  icases Hl with ⟨%ii, %hii, #Hl⟩
  iunfold lisSharedOk at Hl
  icases Hl with ⟨-, #Ha, -⟩
  iunfold addrMethodOk at Ha
  icases Ha with ⟨%x, #Hx, #Ha⟩
  iunfold netAddrOk at Hx
  icases Hx with ⟨%jj, %hx, #Hs, -⟩
  obtain ⟨hx, -⟩ := hx
  subst hx
  iexists ii, jj
  iframe Ha Hs
  ipureintro; exact hii

end defs

end EtcdGrove
end Perennial
