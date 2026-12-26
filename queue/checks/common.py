"""전수 조사 스크립트들이 함께 쓰는 작은 도구."""
import json

_checked = {}


class Mismatch(Exception):
    """성립해야 하는 것이 어긋났다.

    SystemExit로 끝내면 Pool의 일꾼만 죽고 부모는 끝없이 기다린다. 보통 예외라야 부모까지 올라온다.
    """


def need(ok, what):
    """성립해야 하는 것을 확인하고 횟수를 센다. 어긋나면 멈춘다."""
    if not ok:
        raise Mismatch(f"어긋남: {what}")
    _checked[what] = _checked.get(what, 0) + 1


def merge(counts):
    """여러 프로세스가 센 횟수를 합친다."""
    for k, v in counts.items():
        _checked[k] = _checked.get(k, 0) + v


def taken():
    """이 프로세스가 센 횟수를 꺼내고 비운다."""
    out = dict(_checked)
    _checked.clear()
    return out


def emit(**results):
    print(json.dumps({"results": results, "checked": dict(sorted(_checked.items()))},
                     ensure_ascii=False, indent=1))
