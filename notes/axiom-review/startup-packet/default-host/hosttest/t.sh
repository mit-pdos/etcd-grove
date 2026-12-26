# each case in a network namespace of its own
H=$1
run() { echo "--- $1"; unshare -n bash -c "ip link set lo up; $2; timeout 120 $H 2>&1 | cut -c1-300"; echo "exit $?"; }
D='ip link add d0 type dummy; ip link set d0 up'
echo "kernel $(uname -r)"
echo "--- host namespace"; timeout 60 $H
run "no route at all" true
run "address, no default route" "$D; ip addr add 10.1.2.3/24 dev d0"
run "v4 default, no prefsrc" "$D; ip addr add 10.1.2.3/24 dev d0; ip route add default via 10.1.2.1"
run "v4 default with src" "$D; ip addr add 10.1.2.3/24 dev d0; ip route add default via 10.1.2.1 src 10.1.2.3"
run "v4 default on a device with no address" "$D; ip route add default dev d0"
run "v4 blackhole default (no OIF)" "ip route add blackhole default"
run "v6 default only" "$D; ip -6 addr add fd00::5/64 dev d0 nodad; ip -6 route add default via fd00::1"
run "v4 multipath default" "$D; ip addr add 10.1.2.3/24 dev d0; ip route add default nexthop via 10.1.2.1 nexthop via 10.1.2.2"
run "v4 multipath default, 250 next hops" "$D; ip addr add 10.1.2.3/24 dev d0; ip route add default \$(for i in \$(seq 4 253); do echo nexthop via 10.1.2.\$i; done)"
run "v4 default through a nexthop object" "$D; ip addr add 10.1.2.3/24 dev d0; ip nexthop add id 1 via 10.1.2.1 dev d0; ip route add default nhid 1"
run "v4 default via a v6 gateway" "$D; ip addr add 10.1.2.3/24 dev d0; ip -6 addr add fd00::5/64 dev d0 nodad; ip route add default via inet6 fd00::1 dev d0"
echo "--- 50000 routes, one of them changing all the time"
unshare -n bash -c "ip link set lo up; $D; ip addr add 10.1.2.3/24 dev d0; ip route add default via 10.1.2.1; for i in \$(seq 0 195); do for j in \$(seq 0 255); do echo route add 20.\$i.\$j.0/24 dev d0; done; done | ip -batch -; ip route | wc -l; (for k in \$(seq 1 3000); do ip route add 30.0.0.0/24 dev d0; ip route del 30.0.0.0/24 dev d0; done) & timeout 100 $H 1 | cut -c1-300; echo exit \$?; wait"
