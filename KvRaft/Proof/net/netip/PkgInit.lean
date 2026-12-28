-- The copy for the part `KvRaft/` of `Proof/net/netip/PkgInit.lean` (etc/copy-part.py; rerun it, do not edit).
/- The package-initialization instance of `net/netip`: `z4` is a handle of the IPv4 detail, no zone, for good, and `z0`
stays the zero handle (what `Addr.Zone` compares with). -/
module
public import KvRaft.GeneratedProof.net.netip
public import KvRaft.Proof.unique.PkgInit
public import Perennial.Proof.internal.bytealg.Link
public import Perennial.Proof.internal.byteorder.Link
public import Perennial.Proof.strconv.Link

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]

/-- The package's fact (the file header). -/
def netipInit : IProp GF :=
  iprop(typedPointsto (globalAddr z0) (⟨null⟩ : unique.Handle addrDetail) DFrac.discard ∗
    ∃ p : Loc, typedPointsto (globalAddr z4) (⟨p⟩ : unique.Handle addrDetail) DFrac.discard ∗
      unique.handleOf p (zero_val addrDetail))

instance netipInit_persistent : Persistent (netipInit (GF := GF)) := by unfold netipInit; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.net.netip :=
  define_is_pkg_init netipInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.net.netip :=
  build_get_is_pkg_init_wf

theorem netipInit_access : isPkgInit (PROP := IProp GF) pkg_id.net.netip ⊢ netipInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.net.netip

end net.netip
end Perennial
