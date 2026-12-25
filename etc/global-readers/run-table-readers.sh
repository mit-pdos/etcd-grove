#!/usr/bin/env bash
# Are the tables of the vendored idna and norm (etc/omitted-inits.txt) read only by functions that the proof trusts? A host name or a
# NO_PROXY entry that is not ASCII makes net/http read them, and nothing excludes that (notes/axiom-review/omitted-tables/README.md). The axioms then
# describe the library with its tables initialized, and that is enough if no code whose body the proof runs reads them itself.
#  1. No translation of the main tree or of Perennial, and no trusted code, names one of the two packages.
#  2. From every entry point, with none of run-tables.sh's cuts and assumptions: no function with a translated body mentions a table, whoever
#     calls it; and the frontier, the other functions that such a body calls and that reach a table (frontier.go).
# Arguments: `member`, `k8s` or `etcdmain`, as run-tables.sh, then more flags of the tool.
cd "$(dirname "$0")" && mode=$1 && shift || exit 2
root=../..; perennial=$root/.lake/packages/perennial/Perennial
if grep -rnE '(golang_org\.x\.net\.idna|golang_org\.x\.text\.unicode\.norm|x/net/idna|x/text/unicode/norm)\b' --include='*.lean' \
     $root/Code $root/TrustedCode $root/GooseLang $perennial/Code $perennial/TrustedCode $perennial/GooseLang | grep -v ':-- '; then
  echo "FAILED: a translation names one of the packages"; exit 1
fi
grep -rqE 'golang_org\.x\.net\.context' --include='*.lean' $root/Code || { echo "ERROR: the search finds nothing"; exit 2; }
echo "no translation names idna or norm"
bodies=$(mktemp) && trap 'rm -f "$bodies"' EXIT && python3 bodies.py > "$bodies" || exit 2
tables=vendor/golang.org/x/net/idna,vendor/golang.org/x/text/unicode/norm
echo "=== every path"
BARE=1 ./run-tables.sh "$mode" -bodies "$bodies" -vars-of $tables "$@"; status=$?

#  3. Whether grpc is among those readers. It asks net/http for a proxy, and so parses NO_PROXY, only in delegatingresolver.New, which
#     resolver_wrapper.go:89 calls unless the connection has the option WithNoProxy; and only that resolver marks an address (delegatingresolver.go:312
#     and :331) for which http2_client.go:185 dials a proxy. Checked: clientv3's dial is the only caller of grpc.NewClient, and every
#     clientv3.Config made has the option in DialOptions, which dial (client/v3/client.go:329) gives to NewClient last. Then without these two calls:
G=google.golang.org/grpc; c=go.etcd.io/etcd/client/v3
cuts="(*$G.ccResolverWrapper).start\$1>$G/internal/resolver/delegatingresolver.New,$G/internal/transport.dial>$G/internal/transport.proxyDial"
#     Two places make a clientv3.Config without the option:
#     - newClient (client.go:368), only for a nil cfg; its one caller, New (:91), passes &cfg;
#     - v3discovery, for a new cluster with discovery endpoints (etcdserver/bootstrap.go:463). None is ever set: -check, or for etcdmain Args.
S=go.etcd.io/etcd/server/v3
cuts="$cuts,$S/etcdserver.bootstrapNewClusterNoWAL>$S/etcdserver/api/v3discovery.JoinCluster"
facts= check="$c.ConfigSpec.Endpoints=="
if [ "$mode" = etcdmain ]; then
  # embed/etcd.go:808: grpc's gateway connects to its own member without the option; Args says --enable-grpc-gateway=false
  facts="$S/embed.Config.EnableGRPCGateway==,$check"; check=
  # the subcommands gateway and grpc-proxy (etcdmain/main.go:31) and --enable-distributed-tracing (embed/etcd.go:242), as in run-tables.sh
  cuts="$cuts,$S/etcdmain.Main>(*github.com/spf13/cobra.Command).Execute,$S/embed.newTracingExporter"
fi
echo "=== with grpc.WithNoProxy"
BARE=1 ./run-tables.sh "$mode" -bodies "$bodies" -vars-of $tables -cut "$cuts" -assume "$facts" -check "$check" -except "$c.newClient" \
  -options "$c.Config.DialOptions=$G.WithNoProxy" -callers "$G.NewClient=(*$c.Client).dial" "$@" || status=1
exit $status
