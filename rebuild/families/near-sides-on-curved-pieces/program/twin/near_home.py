"""where the program files and the tube tables lie; first = a folder whose files go before those of this one (class 0)"""
import os


class Home(str):
    first = ''

    def __add__(s, name): f = os.path.join(Home.first, name); return f if Home.first and os.path.exists(f) else str.__add__(s, name)


TWIN = Home(os.path.dirname(os.path.abspath(__file__)) + '/')
TUBES = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), 'data', 'tubes') + '/'
