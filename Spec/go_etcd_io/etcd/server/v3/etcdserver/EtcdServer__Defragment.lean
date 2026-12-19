/- Defragmentation borrows the current backend under the server read lock.
The cell selects the mode and the matching member supplies the lend. -/
module
public import Proof.errors.StorageError
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvDfCell

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

def srvDfLoan (s : Loc) (γbe γlv : GName) (d : mvcc.KBReal) (ql : Qp) : IProp GF :=
  iprop(srvBeAddr s ↦{DFrac.own sync.rfrac.half} srvBeIface d.be ∗
    dghostVar γbe (.own sync.rfrac.half.half) (bkKey d) ∗ dghostVar γlv (.own ql) false)

/-- The cell is stable across snapshot installation. Its permission is
instantiated after reading the current backend, including its mode. -/
def srvDfReady (s : Loc) (γbe γlv : GName) : IProp GF :=
  iprop(∃ (γs : GName) (path : GoString) (Tn : IProp GF) (P : backend.BNames → IProp GF) (crash : Bool),
    srvDfCell s γbe γlv γs path Tn P crash ∗
    □ ∀ (d : mvcc.KBReal) (md : backend.BMode .hasLC GF) (ql : Qp),
      ⌜md.tagOf.isSome = crash⌝ -∗ backend.dfLend d.γB md path (srvDfLoan s γbe γlv d ql))

instance srvDfReady_persistent (s : Loc) (γbe γlv : GName) :
    Persistent (srvDfReady (GF := GF) s γbe γlv) := by unfold srvDfReady; infer_instance
theorem srvDfReady_of_cell (s : Loc) (γbe γlv γs : GName) (path : GoString)
    (Tn : IProp GF) (P : backend.BNames → IProp GF) (crash : Bool)
    (hL : ∀ (d : mvcc.KBReal) (md : backend.BMode .hasLC GF) (ql : Qp), md.tagOf.isSome = crash →
      srvDfCell s γbe γlv γs path Tn P crash ⊢
        backend.dfLend d.γB md path (srvDfLoan s γbe γlv d ql)) :
    srvDfCell s γbe γlv γs path Tn P crash ⊢ srvDfReady s γbe γlv := by
  iintro #Hcell
  iunfold srvDfReady
  iexists γs, path, Tn, P, crash; iframe Hcell
  iintro !> %d %md %ql %hm
  iapply hL d md ql hm $$ Hcell

theorem srvDfReady_plain (s : Loc) (γbe γlv γs : GName) (path : GoString)
    (Tn P : IProp GF)
    (hTo : Tn ⊢ ∃ (j : Fs.Ino) (h : Fs.NamesH), backend.dfgDir path j h)
    (hFrom : ∀ (j : Fs.Ino) (h : Fs.NamesH), backend.dfgDir (GF := GF) path j h ⊢ Tn) :
    srvDfCell s γbe γlv γs path Tn (fun _ => P) ⊢ srvDfReady s γbe γlv := by
  apply srvDfReady_of_cell
  intro d md ql hm
  cases md with
  | plain =>
    unfold srvDfLoan
    exact srvDfCell_lend_plain s γbe γlv γs path Tn P hTo hFrom d sync.rfrac.half.half ql
  | crash => simp [backend.BMode.tagOf] at hm


abbrev EtcdServer.Defragment.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30 - 1)] [ReceiptBoundLe GF (2 ^ 63)]
    (s : Loc) (E : apply.AEnv GF) (γp : WTNames) (ql : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvBemuReaderAt s E.γbe E.γlv ∗ dghostVar E.γlv (.own ql) false ∗ levelTok 0 ∗
      srvDfReady s E.γbe E.γlv ∗ srvWTPool E γp }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Defragment")) (Val #()))
  {{ (err : GoInterface), RET #err; storageErrOrNil err ∗ srvBemuReaderAt s E.γbe E.γlv ∗
      dghostVar E.γlv (.own ql) false ∗ levelTok 0 }}

end Perennial.EtcdGrove
end
