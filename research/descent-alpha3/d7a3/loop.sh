cat logs/n17.log logs/n17b.log logs/n17s*.log 2>/dev/null | grep UNSAT | sort -u > logs/n17u.log
for i in 0 1 2 3; do (SKIP=logs/n17u.log LOG=logs/n17s$i.log SHARD=$i/4 timeout 41 python3 gD7.py 0 5 6 17 > logs/n17s$i.out 2>&1 &); done; sleep 43
echo done=$(cat logs/n17.log logs/n17b.log logs/n17s*.log | grep UNSAT | sort -u | wc -l)/74 found=$(cat logs/n17*.log | grep -c FOUND)
