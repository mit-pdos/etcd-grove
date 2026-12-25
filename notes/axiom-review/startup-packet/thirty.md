# The 30 omitted initializers with no accepted reason (p2-su-omit bc8ff97fa46, etc/omitted-inits.txt)
Checked against the Go sources (go1.27.3, grpc v1.84.0, go-cmp v0.7.0; the x/net and json entries partly from etc/omitted-inits.txt). "Seen": what a program could observe that the model lacks.

## A. Our Go model replaces the importer (17). Recommendation: accept, new class "replaced by its model"
The model run for grpc-go / encoding/json imports none of these, so no code in the model reads them. The model itself is what is trusted, and it already is.
google.golang.org/grpc/
 1. balancer/base: a logger and one function variable. Seen: a "balancer" entry in grpclog's cache.
 2. balancer/endpointsharding: a random-number function variable. Seen: nothing.
 3. balancer/pickfirst: a logger; `init` registers the pick_first balancer. Seen: grpclog cache entry; which balancer a client gets (the grpc model decides that).
 4. balancer/pickfirst/internal: three function variables (two random, one timer). Seen: nothing.
 5. balancer/roundrobin: a logger; `init` registers round_robin. Seen: as 3.
 6. internal/balancer/gracefulswitch: one error value. Seen: nothing.
 7. internal/idle: a timer function variable. Seen: nothing.
 8. internal/resolver/delegatingresolver: a logger and the variable holding http.ProxyFromEnvironment. Seen: cache entry; the proxy variable matters only to a dial (the grpc model decides that).
 9. internal/syscall: a logger. Seen: cache entry.
10. internal/transport: 21 variables (pings, limits, error values, code tables; one limit from a GRPC_* variable; one type assertion on a hook) and `init`, which sets grpc/internal.TimeNowFunc. Seen: nothing outside grpc.
others
11. net/http/httputil: 11 error values, tables and a GODEBUG setting; imported only by 10. Seen: nothing (etcd's own httputil package is a different one).
12. encoding/json/internal: 3 variables. 13. json/internal/jsonopts: 6 (default options, two hooks). 14. json/internal/jsonwire: 2 (one a table). Seen: nothing outside encoding/json.
15. encoding/json/jsontext: 28 variables; goose refuses the 12 `Token`s. Seen: as 12.
16. encoding/json/v2: 56 variables; `init` sets 13's two hooks; goose refuses `export`. Seen: as 12.
17. encoding/base32: 2 encodings; imported only by packages left out. Seen: nothing.

## B. Imported only by a package already left out as `large` (3). Recommendation: keep out with that importer
18. database/sql: 12 variables, through prometheus/collectors. Seen: nothing.
19. go-cmp/cmp/internal/diff: one random bit seeded from the clock. Seen: nothing.
20. go-cmp/cmp/internal/value: one reflect type. Seen: nothing.

## C. Copies of CPU features the runtime sets (3). Recommendation: keep out, class `goose`
Translated, they would always be zero, which is wrong; absent is more truthful. Seen: only which assembly path runs.
21. crypto/internal/fips140deps/cpu (26 copies). 22. internal/runtime/gc/scan (1). 23. crypto/internal/fips140/bigmod (1, and an `init` registering it).

## D. Effects outside the package (2). Recommendation: accept for today's programs; revisit both before etcd's own main runs
24. expvar: `init` registers GET /debug/vars on http.DefaultServeMux and publishes `cmdline` and `memstats`.
    Seen today: nothing we found serves DefaultServeMux in etcd's server, client, pkg, api or in examples/.
    Seen under etcd's main: YES. embed/etcd.go:770 serves etcd's own /debug/vars on the client port, listing every published name; the model's answer would lack these two. Harmless only while the handler's spec says nothing of the body.
    Also: Publish panics on a name already used (etcd adds `raft.status` and `file_descriptor_limit`: no clash).
    Cost to model: 689 lines of net/http with bodies and a mux specification.
25. golang.org/x/net/trace: registers /debug/requests and /debug/events on DefaultServeMux; panics if the first is taken (nothing else found that takes it).
    Seen under etcd's main: only at debug log level (embed's registerTrace); our arguments fix the level at error. Cost: 1,219 lines.

## E. Very large tables (5). Recommendation: keep out for size
Constant tables and error values. Seen: nothing until host-name normalisation or P-256 is given a body.
26. golang.org/x/text/unicode/norm. 27. the vendored copy. 3.5 MB of Lean each; did not compile in 15 minutes.
28. golang.org/x/net/idna. 29. the vendored copy. 2.4 MB each; compile not tried.
30. crypto/internal/fips140/nistec: an 88,064-byte table; 8.3 MB, 31 minutes in goose; compile not tried.
