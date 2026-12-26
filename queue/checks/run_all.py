#!/usr/bin/env python3
"""전수 조사를 모두 돌려 results.json을 쓴다. 하나라도 어긋나면 실패한다."""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAMES = ("base_text", "relations", "control", "targets", "concepts", "one_life", "forking", "coin",
         "dimension")

if __name__ == "__main__":
    running = {n: subprocess.Popen([sys.executable, str(HERE / f"{n}.py")], cwd=HERE,
                                   stdout=subprocess.PIPE, text=True, encoding="utf-8")
               for n in NAMES}
    out, failed = {}, []
    for name, p in running.items():
        text, _ = p.communicate()
        if p.returncode:
            failed.append(name)
            continue
        out[name] = json.loads(text)
        print(f"{name}: 확인 {sum(out[name]['checked'].values()):,}회, 어긋남 0")
    if failed:
        sys.exit("실패: " + ", ".join(failed))
    (HERE / "results.json").write_text(json.dumps(out, ensure_ascii=False, indent=1) + "\n",
                                       encoding="utf-8")
