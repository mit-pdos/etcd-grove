#!/usr/bin/env bash
# Can a program of the deployments read a table of the five packages whose initializers the model leaves out for their size
# (etc/omitted-inits.txt)? notes/axiom-review/omitted-tables/README.md says what follows from the answer.
# The question: does an entry point, or a package initializer, reach a function that mentions any package variable of one of them?
# Arguments: `member` (etcd's deployment), `k8s` (the module examples/k8s/dist), `etcdmain` (etcd's own main, on the command line
# Args(c) of examples/etcd/dist/server/etcdmain.go), then more flags of the tool.
D=github.com/mit-pdos/etcd-grove/examples; S=go.etcd.io/etcd/server/v3; X=golang.org/x; h=net/http; hx=vendor/$X/net/http
c=go.etcd.io/etcd/client/v3; t=go.etcd.io/etcd/client/pkg/v3/transport; dir=../../examples
of=$X/text/unicode/norm,$X/net/idna,vendor/$X/text/unicode/norm,vendor/$X/net/idna,crypto/internal/fips140/nistec
mode=$1; shift
case "$mode" in
member) roots="$D/etcd/dist/server.MainDeployment,$D/etcd/dist/client.Orchestrator,$D/etcd/dist/client.NodeDeployment,$D/etcd/dist/readlaunch.Serve,$D/etcd/dist/readlaunch.Node"
        pk="./etcd/..."; inits=$D/etcd/dist/server.init ;;
k8s) roots="$D/k8s/dist.Orchestrator,$D/k8s/dist.NodeDeployment,$D/etcd/dist/server.MainDeployment"; pk="./... $D/etcd/dist/server"; dir=$dir/k8s/dist; inits=$D/k8s/dist.init ;;
etcdmain) roots=$S/etcdmain.Main; pk="./etcd/... $S/etcdmain"; inits=$S/etcdmain.init ;;
*) echo "usage: $0 member|k8s|etcdmain [flags]"; exit 2 ;;
esac

# Never followed. Guards at go1.27.3, the etcd pin and grpc v1.84.0 of examples/go.mod. No cut depends on what a
# peer sends; the assumption on httpguts does (below).
cut() { cuts="$cuts${cuts:+,}$1"; }
#  - auth/store.go:1163: only for the token type "jwt". serverConfig (examples/etcd/dist/server) says "simple"; Args gives no --auth-token.
cut "$S/auth.NewTokenProvider>$S/auth.newTokenProviderJWT"
#  - http2.go:294 registers it under "https", and transport.go:590 takes it out for a request of that scheme only; http2.go:362 makes one
#    for a connection that has TLS or a Transport with Protocols or h2Config, which -check excludes. Every request's URL is "http://"+address.
cut "($h.http2RoundTripper).RoundTrip"

# Assumed.
assume() { facts="$facts${facts:+,}$1"; }
#  - transport.go:1052: the scheme of the request's URL ("http", above)
assume "$h.connectMethod.targetScheme!=https"
#  - no proxy: a member and the health clients return if a proxy variable is set (server.go proxyEnvSet); the other programs do not look
assume "$h.connectMethod.proxyURL=="
#  - host names are ASCII: every address is a dotted IPv4 address (deployment.AddrOk, which every program checks first).
#    httpproxy.idnaASCII is also called on each entry of NO_PROXY, which NO program checks: the README's finding.
assume "$h.idnaASCII>$h/internal/ascii.Is==true"
assume "$hx/httpproxy.idnaASCII>$hx/httpproxy.isASCII==true"
#    httpguts' is also called on the host of a redirect, before etcd's clients refuse it: what a PEER sends (the README's "Peers").
assume "$hx/httpguts.PunycodeHostPort>$hx/httpguts.isASCII==true"

# Checked for each root: no code that runs stores anything in these fields.
check="$h.persistConn.tlsState==,$h.Transport.Protocols==,$h.Transport.h2Config==,$h.Server.Protocols==,$c.Config.TLS==,$t.TLSInfo.EmptyCN=="
# Filled from a command line, and otherwise checked: no discovery, no certificate files.
flags="$c.ConfigSpec.Endpoints==,$t.TLSInfo.CertFile==,$t.TLSInfo.KeyFile==,$t.TLSInfo.TrustedCAFile=="
if [ "$mode" = etcdmain ]; then
  # etcd's flags put these fields' addresses in a flag set; Args gives none of --discovery*, --cert-file, --peer-cert-file, ..., --auto-tls,
  # --peer-auto-tls or --config-file, and EtcdMain refuses an environment with ETCD_*
  assume "$flags,$S/embed.Config.ClientAutoTLS==,$S/embed.Config.PeerAutoTLS=="
  # embed/etcd.go:678: a listen-client URL of scheme "https" or "unixs"; Args gives "http://"
  assume "$S/embed.serveCtx.secure=="
  # etcdmain/main.go:31: only for the subcommands gateway and grpc-proxy; Args' first argument is --name=...
  cut "$S/etcdmain.Main>(*github.com/spf13/cobra.Command).Execute"
  # embed/etcd.go:242: only with --enable-distributed-tracing
  cut "$S/embed.newTracingExporter"
  # keepalive_listener.go:40: only for the scheme "https"; its one caller outside grpc-proxy (listener.go:115) passes "tcp"
  cut "$t.newTLSKeepaliveListener"
else
  check="$check,$flags"
  # client/v3/client.go:360: only for an endpoint "https://" or "unixs:". Every endpoint is a dotted IPv4 address and a port.
  cut "(*$c.Client).credentialsForEndpoint>$c/credentials.NewTransportCredential"
fi

# For the README: DROP=... leaves out the cut or the assumption of that name, LIST=1 lists them, BARE=1 leaves out all, and the checks.
if [ -n "$BARE" ]; then cuts= facts= check=; fi
if [ -n "$DROP" ]; then
  without() { tr , '\n' <<<"$1" | grep -vxF -- "$DROP" | paste -sd,; }
  cuts=$(without "$cuts"); facts=$(without "$facts"); echo "dropped: $DROP"
fi
if [ -n "$LIST" ]; then tr , '\n' <<<"$cuts,$facts"; exit; fi

cd "$(dirname "$0")" && export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.3} GOWORK=off
bin=$(mktemp) && trap 'rm -f "$bin"' EXIT && go build -o "$bin" . || exit 2
# The controls are followed without the cuts and with the facts: x/net/idna.ToASCII reads its tables itself, http.Get reaches the
# vendored ones and nistec through an https URL.
"$bin" -whole -dir $dir -tags netgo,osusergo -vars-of "$of" -roots "$roots,$inits" -cut "$cuts" -assume "$facts" -check "$check" \
  -controls "$h.Get,$X/net/idna.ToASCII" "$@" $pk
