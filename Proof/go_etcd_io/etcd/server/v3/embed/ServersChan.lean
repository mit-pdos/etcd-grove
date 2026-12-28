/-
**`serversC`, the channel on which `serveCtx.serve` hands its servers to `Etcd.Close`** (`server/embed/serve.go`): of a serving context that is served.
(real start-up P11, 2026-12-25)

`serve` sends at most one `*servers` (it serves one of `http` and `https`; the channel has room for two) and closes the channel once, by `closeOnce`: after
`m.Serve` returns, and again in a deferred call. `Etcd.Close` ranges over it, at any time. `isServers` is the channel, in an invariant; `serversTok` the
right of `serve`'s goroutine to send and to close, with what was done so far.

A context that `StartEtcd` closes without serving it has the channel to itself, and needs none of this (`embed.isNoServers`, `StartParts.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (serveCtx)

/-- What `serve` did with `serversC`. -/
structure embed.SrvChanSt where
  /-- It sent its servers. -/
  sent : Bool
  /-- It closed the channel. -/
  closed : Bool

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- `serve`'s half of the state. -/
def embed.serversTok (γt : GName) (st : embed.SrvChanSt) : IProp GF :=
  dghostVar γt (DFrac.own (1 : Qp).half) (st.sent, st.closed)

/-- The channel in the state `st`, what is in it satisfying `S`. -/
def embed.serversState (γ : ChanNames) (S : Loc → IProp GF) (st : embed.SrvChanSt) : IProp GF :=
  iprop(∃ vs : List Loc, ownChan γ Loc (if st.closed then .Closed vs else .Buffered vs) ∗ ⌜st.sent = false → vs = []⌝ ∗ □ [∗list] v ∈ vs, S v)

/-- **`serversC` of a context that is served** (persistent): whatever is received satisfies `S` (persistent facts of the `*servers` sent). -/
def embed.isServers (γ : ChanNames) (γt : GName) (S : Loc → IProp GF) : IProp GF :=
  inv (nroot.@"embed.servers") iprop(∃ st : embed.SrvChanSt, embed.serversTok γt st ∗ embed.serversState γ S st)

instance embed.isServers_persistent (γ : ChanNames) (γt : GName) (S : Loc → IProp GF) :
    Persistent (embed.isServers (GF := GF) (hG := hG) γ γt S) := by
  unfold embed.isServers; infer_instance

/-- **The start**: the empty channel becomes `serversC` of a served context. -/
theorem embed.isServers_init (γ : ChanNames) (S : Loc → IProp GF) :
    ownChan γ Loc (.Buffered []) ⊢ |={⊤}=> ∃ γt : GName, embed.isServers (GF := GF) (hG := hG) γ γt S ∗ embed.serversTok γt ⟨false, false⟩ := by
  iintro Ho
  imod (dghostVar_alloc (GF := GF) (false, false)) with ⟨%γt, Hg⟩
  ihave ⟨H1, H2⟩ := dghostVar_halves γt (false, false) $$ Hg
  imod inv_alloc (nroot.@"embed.servers") ⊤
    iprop(∃ st : embed.SrvChanSt, embed.serversTok γt st ∗ embed.serversState γ S st) $$ [Ho H1] with #Hinv
  · inext
    iexists ⟨false, false⟩
    unfold embed.serversTok embed.serversState
    iframe H1
    iexists []
    simp only [Bool.false_eq_true, ite_false]
    iframe Ho
    isplitr
    · ipureintro; intro _; trivial
    imodintro
    iapply BigSepL.bigSepL_nil.2
    iempintro
  imodintro
  iexists γt
  unfold embed.isServers embed.serversTok
  iframe Hinv H2

private theorem tok_agree (γt : GName) (a b : embed.SrvChanSt) :
    ⊢ embed.serversTok (GF := GF) γt a -∗ embed.serversTok γt b -∗ ⌜a = b⌝ := by
  unfold embed.serversTok
  iintro H1 H2
  ihave %h := dghostVar_agree γt _ _ _ _ $$ H1 H2
  ipureintro
  cases a; cases b; simp_all

private theorem tok_update (γt : GName) (a b c : embed.SrvChanSt) :
    ⊢ embed.serversTok (GF := GF) γt a -∗ embed.serversTok γt b ==∗ embed.serversTok γt c ∗ embed.serversTok γt c := by
  unfold embed.serversTok
  exact dghostVar_update_halves _ γt _ _

/-- **`serversC <- s`**, once, before the channel is closed. -/
theorem embed.isServers_send (γ : ChanNames) (γt : GName) (S : Loc → IProp GF) (s : Loc) (Φ : IProp GF) :
    embed.isServers γ γt S ∗ embed.serversTok γt ⟨false, false⟩ ∗ □ S s ∗ (embed.serversTok γt ⟨true, false⟩ -∗ Φ) ⊢ sendAu γ s Φ := by
  unfold embed.isServers sendAu
  iintro ⟨#Hinv, Ht, #HS, HΦ⟩
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  icases Hi with ⟨%st, Ht2, Hs⟩
  ihave %h := tok_agree γt _ _ $$ Ht Ht2
  subst h
  iunfold embed.serversState at Hs
  icases Hs with ⟨%vs, Ho, %hv, -⟩
  obtain rfl := hv rfl
  simp only [Bool.false_eq_true, ite_false]
  iexists _
  iframe Ho
  dsimp only
  iintro Ho
  imod tok_update γt _ _ ⟨true, false⟩ $$ Ht Ht2 with ⟨Ht, Ht2⟩
  imod Hmask with -
  imod Hclose $$ [Ho Ht2] with -
  · inext
    iexists ⟨true, false⟩
    iframe Ht2
    unfold embed.serversState
    iexists [s]
    simp only [Bool.false_eq_true, ite_false, List.nil_append]
    iframe Ho
    isplitr
    · ipureintro; intro h; cases h
    imodintro
    iapply BigSepL.bigSepL_singleton.2
    iexact HS
  imodintro
  iapply HΦ $$ Ht

/-- `close(serversC)`, once. -/
theorem embed.isServers_close (γ : ChanNames) (γt : GName) (S : Loc → IProp GF) (b : Bool) (Φ : IProp GF) :
    embed.isServers γ γt S ∗ embed.serversTok γt ⟨b, false⟩ ∗ (embed.serversTok γt ⟨b, true⟩ -∗ Φ) ⊢ closeAu γ Loc Φ := by
  unfold embed.isServers closeAu
  iintro ⟨#Hinv, Ht, HΦ⟩
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  icases Hi with ⟨%st, Ht2, Hs⟩
  ihave %h := tok_agree γt _ _ $$ Ht Ht2
  subst h
  iunfold embed.serversState at Hs
  icases Hs with ⟨%vs, Ho, %hv, #Hvs⟩
  simp only [Bool.false_eq_true, ite_false]
  iexists _
  iframe Ho
  dsimp only
  iintro Ho
  imod tok_update γt _ _ ⟨b, true⟩ $$ Ht Ht2 with ⟨Ht, Ht2⟩
  imod Hmask with -
  imod Hclose $$ [Ho Ht2] with -
  · inext
    iexists ⟨b, true⟩
    iframe Ht2
    unfold embed.serversState
    iexists vs
    simp only [ite_true]
    iframe Ho Hvs
    ipureintro; exact hv
  imodintro
  iapply HΦ $$ Ht

/-- **`s, ok := <-serversC`**, by anyone, at any time: the servers sent, or nothing once the channel is closed and empty. Until then it waits. -/
theorem embed.isServers_recv (γ : ChanNames) (γt : GName) (S : Loc → IProp GF) (Φ : Loc → Bool → IProp GF) :
    embed.isServers γ γt S ∗ ((∀ s : Loc, □ S s -∗ Φ s true) ∧ Φ null false) ⊢ recvAu γ Loc Φ := by
  unfold embed.isServers recvAu
  iintro ⟨#Hinv, HΦ⟩
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  icases Hi with ⟨%st, Ht, Hs⟩
  iunfold embed.serversState at Hs
  icases Hs with ⟨%vs, Ho, %hv, #Hvs⟩
  iexists _
  iframe Ho
  cases hc : st.closed <;> rcases vs with _ | ⟨v, vs⟩ <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · itrivial
  · ihave ⟨#Hv, #Hrest⟩ := BigSepL.bigSepL_cons.1 $$ Hvs
    iintro Ho
    imod Hmask with -
    imod Hclose $$ [Ho Ht] with -
    · inext
      iexists st
      iframe Ht
      unfold embed.serversState
      iexists vs
      simp only [hc, Bool.false_eq_true, ite_false]
      iframe Ho Hrest
      ipureintro; intro h; cases hv h
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ
    iexact Hv
  · iintro Ho
    imod Hmask with -
    imod Hclose $$ [Ho Ht] with -
    · inext
      iexists st
      iframe Ht
      unfold embed.serversState
      iexists []
      simp only [hc, ite_true]
      iframe Ho Hvs
      ipureintro; intro _; trivial
    imodintro
    icases HΦ with ⟨-, HΦ⟩
    iexact HΦ
  · ihave ⟨#Hv, #Hrest⟩ := BigSepL.bigSepL_cons.1 $$ Hvs
    iintro Ho
    imod Hmask with -
    imod Hclose $$ [Ho Ht] with -
    · inext
      iexists st
      iframe Ht
      unfold embed.serversState
      iexists vs
      simp only [hc, ite_true]
      iframe Ho Hrest
      ipureintro; intro h; cases hv h
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ
    iexact Hv

/-! ### `closeOnce` -/

/-- `sctx.close()` was called (persistent). -/
def embed.isCtxClosed (sc : Loc) (γt : GName) : IProp GF :=
  iprop(∃ b : Bool, sync.isOnce (structFieldRef serveCtx go!"closeOnce" sc) (embed.serversTok γt ⟨b, false⟩) iprop(True))

instance embed.isCtxClosed_persistent (sc : Loc) (γt : GName) : Persistent (embed.isCtxClosed (GF := GF) (hG := hG) sc γt) := by
  unfold embed.isCtxClosed; infer_instance

/-- **`serve`'s right to close the context**, for its goroutine alone: `sctx.close()` was not called, with what was done with `serversC`; or it was. -/
def embed.ctxCloser (sc : Loc) (γt : GName) : IProp GF :=
  iprop((∃ b : Bool, (structFieldRef serveCtx go!"closeOnce" sc) ↦ (zeroValDef : _root_.Perennial.sync.Once) ∗ embed.serversTok γt ⟨b, false⟩) ∨
    embed.isCtxClosed sc γt)

end defs

end EtcdGrove
end Perennial
